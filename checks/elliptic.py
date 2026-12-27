#!/usr/bin/env python3
"""Independent checks of the reflected Heun pair and Ruijsenaars normalization.

Run with Python 3, sympy and mpmath. No files or network required.
Algebra is exact conditional on the base elliptic identities. Numerical
comparisons use the product definition of R and the theta series separately.
"""
import sympy as sp
import mpmath as mp


def exact():
    x, y, m = sp.symbols("x y m")
    k = m / (1 - m)
    p = x * (1 - x) * (1 - m * x)
    P = x * (1 - x) * (1 + k * x)
    dx = lambda f: sp.diff(f, x)
    groups = []

    def check(label, f):
        value = sp.cancel(f)
        if value != 0:
            raise ArithmeticError((label, value))
        groups.append(label)

    # Derivatives on a reflected test function have opposite signs in odd order.
    u, du, ddu = sp.symbols("u du ddu")
    reflected = -P.subs(x, 1-x)*ddu + dx(P).subs(x, 1-x)*du + k*(1-x)*u
    check("reflection", reflected - (1+k)*(-p*ddu - dx(p)*du - m*x*u) - k*u)
    check("flux reversal", -P.subs(x, 1-x) + (1+k)*p)
    sig = lambda a: (1-a)/(1-m*a)
    h = lambda a: 1/(1-m*a)
    check("involution", sig(sig(x))-x)
    check("Jacobian", dx(sig(x)) + (1-m)*h(x)**2)
    check("quarter reflection", p.subs(x,sig(x))-p*dx(sig(x))**2)
    check("weight", (1-m)*h(x)*h(sig(x))-1)
    # Remove the common sqrt(1-m) before comparing the two kernel orders.
    ul = h(x)/(1-m*sig(x)*y)
    lu = h(sig(y)) * (-sp.diff(sig(y), y))/(1-m*x*sig(y))
    check("kernel orders", ul-lu)
    check("kernel scale", (1-m)*lu - 1/(1+k*(1-x)*(1-y)))
    # Integrate the squared kernel, first in y and then x.
    check("HS primitive y", sp.diff(y/(1-m*x*y), y) - (1-m*x*y)**-2)
    check("HS primitive x", dx(-sp.log(1-m*x)/m) - h(x))
    check("HS original", k*(1-m)/m-1)

    # Formal jets. v = X', v' = 2p', rho = sqrt(v), Y = rho*f(X).
    v, rho, Y, Y1, Y2 = sp.symbols("v rho Y Y1 Y2")
    def Dz(expr):
        return sum(sp.diff(expr, a)*b for a, b in
                   [(x,v), (v,2*dx(p)), (rho,rho*dx(p)/v), (Y,Y1), (Y1,Y2)])

    def reduce_v(expr):
        return sp.cancel(sp.cancel(expr).subs(v**2, 4*p))

    f = Y/rho
    flux = v*Dz(f)/4
    conjugate = 4*rho*(-Dz(flux)/v - m*x*f)
    Veff = dx(dx(p)) - dx(p)**2/(4*p) - 4*m*x
    check("Liouville jets", reduce_v(conjugate + Y2 - Veff*Y))
    W = 1/x - (1+m)/3
    W2 = reduce_v(-2*W + (Dz(Dz(W))/(2*Dz(W)))**2)
    check("duplication", Veff + W2 + 4*(1+m)/3)
    check("shift", (1+k)*Veff/4 + k + (1+k)*W2/4 - (k-1)/3)
    # Independently sum translates by the branch values e_i.
    roots = [(2-m)/3, (2*m-1)/3, -(1+m)/3]
    translated = W
    for i, ei in enumerate(roots):
        factor = sp.prod(ei-ej for j, ej in enumerate(roots) if i != j)
        translated += ei + factor/(W-ei)
    check("four translates", translated - 4*W2)
    check("Jacobi cubic", reduce_v(Dz(W)**2) - 4*sp.prod(W-ei for ei in roots))

    # The factors z and t are interchangeable below. Constants A = prod(1-q^(2n)),
    # b = theta_2(0), c = theta_3(0), d = theta_4(0), Q = q^(1/4).
    A,b,c,d,Q,r = sp.symbols("A b c d Q r")
    pR = 2*r*A**2
    t1,t2,t3,t4 = sp.symbols("t1 t2 t3 t4")
    Xz = 2*(c/b*t1/t4)*(d/b*t2/t4)*(d/c*t3/t4)
    weight = pR**2*t1*t2*t3*t4 / ((2*r*Q*A**3)**2*A**2)
    wconst = b**2/(2*d**2*Q**2*A**4)
    check("weight constant", weight/(Xz*t4**4) - wconst)
    check("kernel constant", wconst*A**2*d**2 - b**2/(2*Q**2*A**2))
    check("boundary ratio", (t1*t2/(2*r*Q*A**3)**2)/Xz -
          b**2*t4**3/(2*d**2*t3*(2*r*Q*A**3)**2))
    # DLMF 20.7.2, 20.7.3 and 20.7.9, with a = theta_1^2/theta_4^2.
    a, a1 = sp.symbols("a a1")
    q3 = lambda h: (c**2-b**2*h)/d**2
    q2 = lambda h: (b**2-c**2*h)/d**2
    lhs = sp.cancel(q3(a)*q3(a1)-q2(a)*q2(a1))
    check("addition", lhs.subs(c**4, d**4+b**4) - (1-a*a1))
    check("modulus", (b/c)**4*(c/b)**2*a*(c/b)**2*a1 - a*a1)
    print("EXACT conditional algebra:", len(groups), "zero residuals")
    print(", ".join(groups))


def numerical(m):
    K = mp.ellipk(m)
    Kp = mp.ellipk(1-m)
    r = mp.pi/(2*K)
    q = mp.exp(-2*r*Kp)
    n = int(mp.ceil(mp.log(mp.eps)/(2*mp.log(q)))) + 6
    A = mp.fprod(1-q**(2*j) for j in range(1,n+1))
    pR = 2*r*A*A
    theta = lambda j,z: mp.jtheta(j,r*z,q)
    c = 2*mp.fprod(1+q**(2*j) for j in range(1,n+1))**4
    residuals = {}

    def compare(name, value, expected):
        err = abs(value-expected)/max(mp.mpf(1), abs(expected))
        residuals[name] = max(residuals.get(name, 0), err)
        if not mp.isfinite(err) or err > mp.mpf("1e-51"):
            raise ArithmeticError((name, m, value, expected, err))

    # Ruijsenaars' (1.8), (1.11), (1.13), without evaluating a theta quotient.
    odd = [q**(2*j+1) for j in range(n)]
    def R(z):
        B = mp.exp(2j*r*z)
        return mp.fprod((1-u*B)*(1-u/B) for u in odd)
    def s(z):
        return R(z+1j*Kp)/(1j*pR*mp.exp(-1j*r*z))
    def w(z):
        return pR**2*s(z)*s(K-z)*R(z)*R(K-z)
    def X(z):
        return mp.ellipfun('sn',z,m)**2
    def v(z):
        return 2*mp.fprod(mp.ellipfun(a,z,m) for a in ('sn','cn','dn'))
    def wp(z):
        return 1/X(z) - (1+m)/3
    def core2(z):
        return s(z)*s(K-z)/v(z)

    compare("scale",c,theta(2,0)**2/(2*mp.sqrt(q)*A*A))
    for i,j in [(1,2),(2,5),(3,3),(5,9),(8,1),(9,8)]:
        z,t = i*K/10, j*K/10
        compare("reflection", X(K-z),(1-X(z))/(1-m*X(z)))
        compare("R", R(z), theta(4,z)/A)
        compare("s", s(z), theta(1,z)/(r*mp.jtheta(1,0,q,1)))
        compare("addition", theta(4,0)**2*theta(4,z+t)*theta(4,z-t),
                theta(4,z)**2*theta(4,t)**2*(1-m*X(z)*X(t)))
        kernel = mp.sqrt(w(z)*w(t))/(R(z+t)*R(z-t))
        compare("kernel",kernel,c*mp.sqrt(v(z)*v(t))/(1-m*X(z)*X(t)))
        reflected = mp.sqrt(1-m)/c * mp.sqrt(w(z)*w(K-t))/(R(z+K-t)*R(z-K+t))
        compare("signed kernel",reflected,mp.sqrt(v(z)*v(t))/(1 + (m/(1-m))*(1-X(z))*(1-X(t))))
        compare("wp translates",sum(wp(z+h) for h in (0,K,1j*Kp,-K-1j*Kp)),4*wp(2*z))
        rho = lambda a: mp.sqrt(v(a))
        veff = mp.diff(rho,z,2)/rho(z) - 4*m*X(z)
        compare("Liouville",veff,-wp(2*z)-4*(1+m)/3)
        compare("left even", core2(-z),core2(z))
        compare("right even",core2(2*K-z),core2(z))
    # One explicit Neumann multiplier on the core. Each endpoint has a
    # vanishing Jacobian and a vanishing first derivative of the quotient.
    def pulled(a):
        return mp.sqrt(core2(a))*mp.cos(2*r*a)
    for end, side in ((0,1),(K,-1)):
        eps = side*mp.mpf("1e-7")*K
        if core2(end+eps).real <= 0:
            raise ArithmeticError("core sign")
        def flux(step):
            z = end+step
            return v(z)*mp.diff(pulled,z)/4
        if abs(flux(eps)/flux(eps/2)-4) > mp.mpf("1e-6"):
            raise ArithmeticError("numerical flux order")
    print("m =",mp.nstr(m,6),"c =",mp.nstr(c,22),"terms =",n,
          "max scaled residual =",mp.nstr(max(residuals.values()),4))
    return residuals


if __name__ == '__main__':
    exact()
    mp.mp.dps = 75
    print("NUMERICAL only: 75 decimal digits, six pairs per parameter")
    for a,b in ((1,8),(1,2),(9,10),(99,100)):
        result = numerical(mp.mpf(a)/b)
    print("Tests:",", ".join(result))
    print("Neumann flux decay: 8 endpoint ratios within 1e-6 of four")
