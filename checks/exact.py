#!/usr/bin/env python3
"""Finite exact checks for the Heun trace coefficient retained from RC2.

Run with Python 3.9+ and no external packages. The tests only cover j=0..8.
All polynomial coefficients are integers or fractions. No use of assert,
floating-point evaluation, a CAS, RC1 code, or generated reference data.

Four routes
  * Compose differential expressions on the right by Leibniz's rule.
  * Propagate Laurent monomials and apply the Bernoulli functional.
  * Power the principal-axis spin Hamiltonian. Interpolate even and odd
    dimensions separately in z=1-N^2, with unused dimensions for validation.
  * Enumerate weighted radial walks in d,e,z, keeping all coefficients.
The first two routes give polynomials in k. The last two give polynomials
in k and z after d=k-1, e=k. Dimension zero corresponds to z=1.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, factorial

LIMIT = 8


def check(ok, where):
    if not ok:
        raise ArithmeticError(where)


def clean(poly):
    return {m: c for m, c in poly.items() if c}


def equal(p, q, where):
    p, q = clean(p), clean(q)
    if p != q:
        m = min(i for i in p.keys() | q.keys() if p.get(i, 0) != q.get(i, 0))
        raise ArithmeticError(f"{where}, monomial {m}: {p.get(m, 0)} != {q.get(m, 0)}")


# Each tuple is (v exponent, derivative order, k exponent, integer).
# L = g D^2 + g' D + v - 1, with g=v(v-1)(v-1-k).
CUBIC = [(3, 0, 1), (2, 0, -2), (2, 1, -1), (1, 0, 1), (1, 1, 1)]
L = ([(r, 2, h, c) for r, h, c in CUBIC]
     + [(r-1, 1, h, r*c) for r, h, c in CUBIC]
     + [(1, 0, 0, 1), (0, 0, 0, -1)])


def compose_right(old):
    out = defaultdict(int)
    for (r, i, h), a in old.items():
        for p, m, q, b in L:
            for t in range(min(i, p)+1):
                weight = comb(i, t) * comb(p, t) * factorial(t)
                out[r+p-t, i+m-t, h+q] += a*b*weight
    return clean(out)


def diagonal(terms, omit_denominator=False):
    log = defaultdict(int)
    for (r, i, h), c in terms.items():
        if r == i:
            log[h] += Q(c * (-1)**i * factorial(i), 1 if omit_denominator else i+1)
    return clean(log)


def rational_part(terms, k):
    value = Q(0)
    for (r, i, h), c in terms.items():
        if r != i:
            value += (Q(c * (-1)**i * factorial(i), i+1) * k**h
                      * (Q(1+k)**(r-i)-1) / (r-i))
    return value


def bernoulli(n):
    out = [Q(1)]
    for m in range(1, n+1):
        out.append(-sum(comb(m+1, i)*out[i] for i in range(m)) / (m+1))
    return out


def laurent_step(old):
    # Keys record the offset from the input n and powers of k,n.
    out = defaultdict(int)
    for (r, h, m), c in old.items():
        for t in range(3):
            up = comb(2, t)*(r+1)**(2-t)
            down = comb(2, t)*r**(2-t)
            stay = (r*(r+1), 2*r+1, 1)[t]
            out[r+1, h+1, m+t] += c*up
            out[r-1, h, m+t] -= c*down
            out[r, h, m+t] += c*stay
            out[r, h+1, m+t] -= c*stay
    return clean(out)


def average(terms, numbers):
    out = defaultdict(int)
    for (r, h, m), c in terms.items():
        if r == 0:
            out[h] += c*numbers[m]
    return clean(out)


def spin(N):
    # Integer matrix of 4[(1-k)Jx^2 + (2-k)Jy^2 + (1-2k)Jz^2].
    # Jx=(J+ + J-)/2, Jy=(J+ - J-)/(2i), Jz=n-(N-1)/2.
    # This matrix connects n to n and n±2, independently of the
    # tridiagonal differential realization. Accumulate all k powers.
    columns = []
    for n in range(N):
        cross = n*(N-n) + (N-1-n)*(n+1)
        zz = (2*n-N+1)**2
        col = [(n, 0, 3*cross + zz), (n, 1, -2*(cross+zz))]
        if n+2 < N:
            col.append((n+2, 0, -(N-1-n)*(N-2-n)))
        if n >= 2:
            col.append((n-2, 0, -n*(n-1)))
        columns.append(col)
    traces = [defaultdict(int) for _ in range(LIMIT+1)]
    for start in range(N):
        state = {(start, 0): 1}
        for j in range(LIMIT+1):
            for (n, h), c in state.items():
                if n == start:
                    traces[j][h] += c
            if j < LIMIT:
                nxt = defaultdict(int)
                for (n, h), c in state.items():
                    for m, q, a in columns[n]:
                        nxt[m, h+q] += a*c
                state = clean(nxt)
    return [{h: Q(c, N*4**j) for h, c in row.items() if c}
            for j, row in enumerate(traces)]


def interpolate(samples):
    # Exact Lagrange interpolation of k-polynomial values at distinct z.
    out = defaultdict(int)
    for x, value in samples:
        basis = [1]
        denom = 1
        for y, _ in samples:
            if x != y:
                basis = [a-y*b for a, b in zip([0]+basis, basis+[0])]
                denom *= x-y
        for h, c in value.items():
            for r, b in enumerate(basis):
                out[h, r] += Q(b, denom)*c
    return clean(out)


def specialize_z(poly, z):
    out = defaultdict(int)
    for (h, r), c in poly.items():
        out[h] += c*z**r
    return clean(out)


def potentials():
    # Monomial keys are exponents of d and e. Include v_0 separately.
    c = [{}, {(2, 0): Q(1, 15), (0, 1): Q(1, 5)},
         {(3, 0): Q(2, 189), (1, 1): Q(1, 21)}]
    for l in range(3, LIMIT+1):
        out = defaultdict(int)
        scale = Q(6, 2*l*(2*l-1)-12)
        for i in range(1, l-1):
            for (p, q), a in c[i].items():
                for (s, t), b in c[l-1-i].items():
                    out[p+s, q+t] += scale*a*b
        c.append(clean(out))
    return [{(1, 0): Q(1, 3)}] + [
        {m: a*4**(l-1) for m, a in c[l].items()} for l in range(1, LIMIT+1)]


def radial():
    # Forward paths start at zero. A height larger than the remaining
    # number of steps cannot return because the sole descent has length one.
    v = potentials()
    state = {(0, 0, 0, 0): Q(1)}
    for j in range(LIMIT+1):
        yield {(p, q, r): c for (n, p, q, r), c in state.items() if n == 0}
        if j == LIMIT:
            return
        nxt = defaultdict(int)
        for (n, p, q, r), c in state.items():
            if n:
                weight = c*Q(n, 8*(2*n+1))
                nxt[n-1, p, q, r] += weight*(4*n*n-1)
                nxt[n-1, p, q, r+1] += weight
            for l in range(LIMIT-j-n):
                weight = c*Q(2*n+1+l, 2*n+1)
                for (a, b), t in v[l].items():
                    nxt[n+l, p+a, q+b, r+1] += weight*t
        state = clean(nxt)


def weighted_to_k(poly):
    out = defaultdict(int)
    for (p, q, r), c in poly.items():
        for h in range(p+1):
            out[h+q, r] += c*comb(p, h)*(-1)**(p-h)
    return clean(out)


def run():
    check(LIMIT == 8, "the documented range changed")
    dimensions = range(1, 2*(LIMIT+2)+1)
    data = {N: spin(N) for N in dimensions}
    B = bernoulli(2*LIMIT)
    check(B[1] == Q(-1, 2), "Bernoulli convention")
    normal = laurent = {(0, 0, 0): 1}
    radial_rows = list(radial())
    check(len(radial_rows) == LIMIT+1, "radial row count")
    checks = {(0, 1): (Q(0), Q(1)), (1, 1): (Q(1, 3), Q(0)),
              (2, 1): (Q(2, 15), Q(1, 15)), (3, 1): (Q(17, 105), Q(0)),
              (1, 2): (Q(2, 3), Q(1, 3))}
    tested = terms = held = 0
    for j, poly in enumerate(radial_rows):
        if j:
            normal = compose_right(normal)
            laurent = laurent_step(laurent)
        check(all(i <= 2*j and h <= j and r <= 3*j for r, i, h in normal),
              f"normal support j={j}")
        log = diagonal(normal)
        equal(log, average(laurent, B), f"Bernoulli j={j}")
        check(all(p+2*q == j and r <= j and c > 0
                  for (p, q, r), c in poly.items()), f"weights j={j}")
        for q in range(j//2+1):
            check(poly.get((j-2*q, q, j), 0) > 0, f"leading z term j={j}, q={q}")
            terms += 1
        expected = weighted_to_k(poly)
        equal(log, specialize_z(expected, 1), f"radial dimension zero j={j}")
        for parity in (0, 1):
            nodes = [N for N in dimensions if N % 2 == parity]
            sample = [(1-N*N, data[N][j]) for N in nodes[:j+1]]
            got = interpolate(sample)
            equal(got, expected, f"spin parity={parity} j={j}")
            equal(specialize_z(got, 1), log, f"spin dimension zero j={j}")
            for N in nodes[j+1:]:
                equal(specialize_z(got, 1-N*N), data[N][j], f"holdout N={N}, j={j}")
                held += 1
        for (degree, k), pair in checks.items():
            if degree == j:
                got = (rational_part(normal, k), sum(c*k**h for h, c in log.items()))
                check(got == pair, f"normalization j={j}, k={k}")
                tested += 1
        if j == 1:
            equal(log, {0: Q(-1, 3), 1: Q(1, 3)}, "first trace coefficient")
            check(diagonal(normal, omit_denominator=True) != log,
                  "negative control failed: diagonal denominator")
            opposite = B.copy()
            opposite[1] = -opposite[1]
            check(average(laurent, opposite) != log,
                  "negative control failed: Bernoulli convention")
    check(tested == len(checks) and terms == 25 and held == 90, "coverage")
    print("PASS finite checks only, j=0..8, exact integers and rational numbers")
    print("All k coefficients agree: right normal ordering, Laurent Bernoulli mean,")
    print("principal-axis spin interpolation at N=0, weighted radial recurrence.")
    print("All (k,z) coefficients agree for separate even and odd interpolation, z=1-N^2.")
    print(f"Dimensions N=1..20, {held} unused dimension/degree pairs verified.")
    print(f"{terms} strictly positive leading mixed coefficients, {tested} exact (A,B) pairs.")
    print("Rejected both mutations: missing 1/(i+1) and reversed Bernoulli B1.")
    print("These diagnostics do not prove general identities or analytic trace statements.")


if __name__ == "__main__":
    run()
