"""Finite error-bounded diagnostics for the actual double integral, formula (2.2).
All endpoints and bounds are fractions. No grid or floating point quadrature.
The comparison target alone uses the right normal ordering from exact.py.
"""
from fractions import Fraction as Q
from math import comb
from collections import defaultdict
from functools import lru_cache
import exact


def mul(A, B):
    C = defaultdict(int)
    for (i, j), c in A.items():
        for (p, q), d in B.items():
            C[i+p, j+q] += c*d
    return exact.clean(C)


def add(A, B, factor=1):
    C = defaultdict(int, A)
    for index, coefficient in B.items():
        C[index] += factor*coefficient
    return exact.clean(C)


def deriv(P):
    return {(i-1, j): i*c for (i, j), c in P.items() if i}


def step(N, s, k):
    # H(N / R^s) with R=1+kxt. Each derivative raises the denominator by one.
    P = {(1, 0): 1, (2, 0): k-1, (3, 0): -k}
    R = {(0, 0): 1, (1, 1): k}
    def diff(A, m):
        return add(mul(R, deriv(A)), mul(deriv(R), A), -m)
    W = mul(P, diff(N, s))
    return add(mul(mul(N, mul(R, R)), {(1, 0): k}), diff(W, s+1), -1)


@lru_cache(None)
def J(a, n):
    return Q(1, (a+n+1)*comb(a+n, a))


@lru_cache(None)
def moment(a, b, n):
    # Integral on the unit square of x^a t^b (1-xt)^n.
    if a != b:
        return (J(a, n)-J(b, n))/(b-a)
    return J(a, n)*(harm[a+n+1]-harm[a])


def enclosure(N, s, k):
    rho = k/(1+k)
    scale = k/(1+k)**s
    limit = sum(abs(a) for a in N.values()) * scale
    total, u = Q(0), Q(1)
    for n in range(1001):
        total += u * sum(c * moment(a, b, n) for (a, b), c in N.items())
        u *= rho*Q(n+s, n+1)
        ratio = rho*Q(n+1+s, n+2)
        if ratio < 1 and limit*u/(1-ratio) < Q(1, 10**24):
            return scale*total, limit*u/(1-ratio), n
    raise ArithmeticError("insufficient truncation")


def check_all():
    count = 0
    for k in [Q(1, 2), Q(1), Q(2)]:
        q = k/(2+k)
        terms = 80
        log_mid = sum(2*q**(2*i+1)/(2*i+1) for i in range(terms))
        log_err = 2*q**(2*terms+1)/((2*terms+1)*(1-q*q))
        N = {(0, 0): 1}
        ordered = {(0, 0, 0): 1}
        for j in range(6):
            mid, err, n = enclosure(N, 2*j+2, k)
            A = exact.rational_part(ordered, k)
            B = sum(c*k**h for h, c in exact.diagonal(ordered).items())
            gap = abs(A+B*log_mid-mid)
            radius = err+abs(B)*log_err
            exact.check(gap <= radius and gap+radius < Q(1, 10**23), (j,k))
            if j == 0 and k != 1:
                exact.check(abs(log_mid-mid/k) > log_err+err/k, "missing prefactor undetected")
            print(f"k={str(k):>3} j={j} last={n:3}  A={A}  B={B}  overlap, distance < 10^(-23)")
            N, ordered = step(N, 2*j+1, k), exact.compose_right(ordered)
            count += 1
    exact.check(count == 18, "coverage")
    print("PASS 18 certified comparisons, two missing-prefactor controls. Finite diagnostics only.")


harm = [Q(0)]
for i in range(1, 1100):
    harm.append(harm[-1]+Q(1, i))

if __name__ == "__main__":
    check_all()

