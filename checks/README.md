# Independent finite checks

Run `sh check.sh` here with standard-library Python. A discrepancy or exhausted truncation budget raises an exception. The three reference outputs use exact integers and fractions throughout. No theorem depends on these runs.

## Polynomial tests

The right Leibniz composition in exact.py builds the affine normal order. Independent walks use the original tridiagonal matrix with variable input exponent. A third calculation uses the principal-axis spin Hamiltonian and interpolates even and odd dimensions separately. A fourth expands the radial weights in two homogeneous variables and the continued dimension variable. All degrees 0 through 8 are covered, including degree zero and the two exceptions in the seed recurrence. Degree at most $j$ in $z=1-N^2$ follows from the path and degree arguments in the paper. For each parity $j+1$ distinct nodes suffice. Remaining nodes test the interpolation. The comparison takes all polynomial coefficients, with no rounding. The script tests two deliberate changes to the diagonal factor and the Bernoulli convention.

## Direct integral enclosures

In enclose.py only the target $A+B\log(1+k)$ uses the affine normal order. The independent side applies the differential expression in the original $x$ variable, exactly differentiating $N/R^m$ with $R=1+kxt$. The numerator after differentiation is $RN_x-mR_xN$ over $R^{m+1}$. Multiplying by the second kernel leaves a polynomial numerator over $R^s$ with $s=2j+2$. Put $\rho=k/(1+k)$. We expand
$$
 R^{-s}=(1+k)^{-s}\sum_{n\ge0}\binom{n+s-1}{n}\rho^n(1-xt)^n .
$$
The series converges uniformly by the ratio bound. Write $u_n=\binom{n+s-1}n\rho^n$. After term $L$ the absolute error in the weighted double integral is bounded by
$$
 \frac{k\|N\|_1}{(1+k)^s}\frac{u_{L+1}}{1-\rho(L+1+s)/(L+2)}
$$
once the denominator is positive. The norm sums absolute coefficients. The ratio decreases or is constant. The program stops when this bound is strictly below $10^{-24}$.

Let $J(a,n)=a!n!/(a+n+1)!$ and $H_m=\sum_{i=1}^m1/i$. Substitution $u=xt$ gives the exact integral of $x^at^b(1-xt)^n$ as $(J(a,n)-J(b,n))/(b-a)$ for $a\ne b$. For $a=b$ one integrates $-u^a\log u$ against $(1-u)^n$, obtaining $J(a,n)(H_{a+n+1}-H_a)$ by differentiating the finite product $n!/\prod_{i=1}^{n+1}(a+i)$. This derivative is justified by the integrable bound $u^{-1/2}|\log u|$ near any nonnegative $a$.

On the target side put $q=k/(2+k)$. The first 80 terms of $2\sum_{i\ge0}q^{2i+1}/(2i+1)$ approximate the logarithm with error at most $2q^{161}/(161(1-q^2))$. We require interval overlap and bound the distance between any two points of the intervals by $10^{-23}$. Tests use $j=0,\ldots,5$ at $k=1/2,1,2$. Two controls deliberately remove the prefactor $k$. Overlap does not imply equality. The general identity is proved separately.


## Spin matrices and elliptic correspondence

UniqueSpin.py checks the intertwining and its inverse-free matrix identity at finite jets, edge cases, commutators and continued values using rational arithmetic. See UniqueSpin.txt for counts. Keep Python assertions enabled for all scripts.

Optional `python3 -B elliptic.py` uses SymPy 1.14.0 and mpmath 1.3.0. It checks exact rational identities conditional on the elliptic input, then samples products and theta series at 75 digits. See [the calculation](../ELLIPTIC.md) and elliptic.txt. Floating residuals can vary and are not enclosures. This optional diagnostic is excluded from the exact comparison script.
