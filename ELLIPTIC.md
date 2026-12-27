# Independent check of the Ruijsenaars comparison

The constants, signs, core inclusion and Hilbert–Schmidt normalization in §2 of the manuscript check out for every real k > 0. The positive scalar can also be written explicitly. The involution becomes ordinary reflection on the Jacobi interval. Both observations make the extent of the overlap with the classical spectrum especially transparent.

I used the [published PDF](https://sigma-journal.com/2009/049/sigma09-049.pdf) of S. N. M. Ruijsenaars, *Hilbert–Schmidt Operators vs. Integrable Systems of Elliptic Calogero–Moser Type III. The Heun Case*, [SIGMA 5 (2009), 049](https://doi.org/10.3842/SIGMA.2009.049), especially (1.1)–(1.18), (2.7)–(2.8), Lemma 2.3, (2.13) and Theorem 2.4. The row sums in (1.5) equal one. The vector with four entries 1/2 is fixed, belongs to the restricted parameter region and has coupling sum parameter one.

## Reflection and the original sign

The reflected leading coefficient is $(1+k)p(x)$. The reflected flux acquires a minus sign, which interchanges the two zero limits. The potential becomes $k-kx$. This gives the claimed affine differential expression on the full maximal domain.

For $m=k/(1+k)$ one finds $-\sigma'(x)=(1-m)/(1-mx)^2$ and $p(\sigma(x))=\sigma'(x)^2p(x)$. Thus the increasing inverse Jacobi coordinate $Z(x)=\int_0^x dt/(2\sqrt{p(t)})$ satisfies $Z(\sigma(x))=K-Z(x)$. The square root of the Jacobian in U cancels the two Jacobian factors in $JUJ^{-1}$. Consequently this conjugate is $S h(z)=h(K-z)$. Changing variables in $L_m U$ and applying U directly to the first argument of the kernel in $U L_m$ both give $\sqrt{1-m}/[1-m(x+y-xy)]$.

With $W=JR$ and $T(g)=I(g)I(g)^*$, the resulting formulas are
$$
W K_k W^{-1}=\frac{\sqrt{1-m}}{c_m} I(g)S,
\qquad W K_k^2 W^{-1}=\frac{1-m}{c_m^2}T(g).
$$
Here S commutes with $I(g)$. In particular the squared correspondence loses reflection parity. The kernel of $L_m$ expands uniformly as $\sum_{n\ge0}m^n x^ny^n$, so its quadratic form is a sum of nonnegative multiples of squared moments and is strictly positive on nonzero vectors by polynomial density.

## Exact kernel normalization

Let $q=\exp(-\pi K'/K)$, $A=\prod_{n\ge1}(1-q^{2n})$, $r=\pi/(2K)$ and $\Theta_j(z)=\theta_j(rz,q)$. Write $b=\Theta_2(0)$ and $d=\Theta_4(0)$. The constant denoted by p in Ruijsenaars (1.11) is $p_R=2rA^2$. The product and sigma formulas give
$$
R_{\rm Rui}(z)=\Theta_4(z)/A,\qquad
s(z)=\Theta_1(z)/(2r q^{1/4} A^3).
$$
The theta derivative in the sigma formula is in the angular argument. This accounts for r. From the Jacobi quotients,
$$
X'=\frac{2d^2}{b^2}\frac{\Theta_1\Theta_2\Theta_3}{\Theta_4^3},
\qquad w(g;z)=\frac{b^2}{2d^2\sqrt q A^4}X'(z)\Theta_4(z)^4.
$$
Using the addition identity in the denominator of (1.4)–(1.6) now gives
$$
c_m=\frac{b^2}{2\sqrt q A^2}
=2\prod_{n\ge1}(1+q^{2n})^4.
$$
The trigonometric limit is 2. Integrating $(1-mxy)^{-2}$ in y yields $(1-mx)^{-1}$, hence $\|I(g)\|_{\rm HS}^2=c_m^2[-\log(1-m)]/m$. The squared operator contributes the factor $k(1-m)/c_m^2=m/c_m^2$ to the weighted trace. In order zero this gives $-\log(1-m)=\log(1+k)$.

The theta conventions were checked against the NIST DLMF [§20.5](https://dlmf.nist.gov/20.5), [§20.7](https://dlmf.nist.gov/20.7), [§22.2](https://dlmf.nist.gov/22.2) and [§23.6](https://dlmf.nist.gov/23.6). In particular, (20.7.9) gives a difference of two products. Substitution of (20.7.2), (20.7.3) and (20.7.5) gives the displayed identity in the manuscript.

## Differential expression and closure

Put $v=X'$, $\rho=\sqrt v$. Since $v^2=4p$ and $v'=2p'$, the potential after multiplication by four is
$$
\rho''/\rho-4mx=p''-p'^2/(4p)-4mx.
$$
With $\wp(z)=1/x-(1+m)/3$, the [duplication formula](https://dlmf.nist.gov/23.10#E7) reduces this to $-\wp(2z)-4(1+m)/3$. The four translates sum to $4\wp(2z)$, also checked by the half-period addition formula using the three branch values $(2-m)/3,(2m-1)/3,-(1+m)/3$. Each coupling weight is $-1/4$. The final constant is $k-(1+k)(1+m)/3=(k-1)/3$.

On the core of Lemma 2.3 the square of the prefactor remaining after division by $\rho$ is
$$
\frac{s(z)s(K-z)}{X'(z)}
=\frac{b^2}{2d^2(2r q^{1/4} A^3)^2}
\frac{\Theta_4(z)^3}{\Theta_3(z)}.
$$
The quotient is positive and analytic on the closed real segment and even about both ends by the cosine series. Its positive square root shares these properties. The full quotient h, after multiplying by a core function, is $C^2$ with zero endpoint derivatives. Thus $pf'=v h'/4$ tends to zero at both ends. In the interior the representatives are locally absolutely continuous, and the image under the differential expression is square integrable by unitary conjugation on the core. Since the target is closed, inclusion extends from the core to the source closure. The self-adjoint operators then coincide. For a real starting space, take its complexification for this argument.

## Computational scope

Run `python3 checks/elliptic.py` from the package root with SymPy and mpmath. The exact stage obtained 21 zero rational residuals, conditional on the basic elliptic identities. It checks the differential action on independent jets. The numerical stage compared the defining product for R, including an imaginary translate for s, to independent theta series and Jacobi evaluations. It also tested the original signed kernel, endpoint parity and both potential formulas. At 75 decimal digits with six point pairs per parameter the results were

| m | cₘ | Maximum scaled residual |
| --- | --- | --- |
| 0.125 | 2.0005572008145017044 | 3.728 × 10⁻⁷⁵ |
| 0.5 | 2.0150096025416077798 | 4.100 × 10⁻⁷⁵ |
| 0.9 | 2.1652892381854842986 | 2.636 × 10⁻⁷⁵ |
| 0.99 | 2.6627244803568945680 | 3.731 × 10⁻⁷⁵ |

Residuals use absolute error divided by the larger of one and the expected magnitude. A separate endpoint test used the multiplier $\cos(2rz)$ and sampled the flux at distances $10^{-7}K$ and $10^{-7}K/2$ from either end. All eight ratios were within $10^{-6}$ of four, consistent with quadratic decay. These are diagnostics without rigorous rounding or truncation bounds. The analytic core argument and the cited source supply the domain information. This check adds no Lean theorem.
