# Claims and their closest antecedents

Review date 27 December 2026, Japan. This is a targeted comparison, not a certification of priority. Published formulas, deductions made here and proposed contributions are separated below. Further references by section appear in the paper.

| Question | Closest verified comparison | Assessment for this candidate |
| --- | --- | --- |
| Integral kernel | [DLMF 31.10(i)](https://dlmf.nist.gov/31.10) and [El-Jaick and Figueiredo §2.3](https://arxiv.org/abs/1002.4559v3) specialize at the five Heun parameters equal to one and singularity −1/k. | Classical Lambe–Ward kernel. The trace prefactor, choice of domain and order of differentiation are part of this particular calculation. |
| Positive integral operator | [Ruijsenaars](https://doi.org/10.3842/SIGMA.2009.049), equations (1.1)–(1.18), (2.7)–(2.8), Lemma 2.3 and Theorem 2.4. | Precise unitary correspondence for the square at equal couplings 1/2. The unsquared transform carries a reflection. See [the normalization derivation](ELLIPTIC.md). Commutation and a common basis cannot support a broad originality claim. |
| Polynomial moments | The zeroth trace follows by a single elementary integral. In the elliptic model, higher moments are the same spectral sums after a scalar and an affine change. | The equality of sums is distinct from their *evaluation*. No checked source was found giving the general logarithmic coefficient as this continued dimension-zero trace. |
| Spin polynomial | Grosset–Veselov, Theorems 3.1–3.3 and 4.1. | Polynomiality, reflection, vanishing and the leading term are prior. The derivative at the center follows by division by the dimension. The independent step is to show what that derivative equals in the integral problem. |
| Recurrence and signs | Sun–Dong (7)–(8) and the leading-symbol formula of Grosset–Veselov. | The commutator and positivity in the top power alone have antecedents. Extending cyclicity across the singular coefficient boundary, the nonnegative recursion for the remaining terms, and positivity at dimension zero are the narrower contributions proposed for review. |
| Arithmetic | Hermite–Lindemann and the parity/sign argument. | A consequence, conditional only on belonging to the stated algebraic parameter range. No new transcendence principle is claimed. |

## Limits and recent results

[Valent (1986)](https://doi.org/10.1137/0517049), *SIAM J. Math. Anal.* 17(3), 688–703, has been examined in full. The formula and equation numbers below refer to the printed journal. No broader absence of prior art is inferred.

In §2, Theorem 1, equation (2.6), p. 691, Valent relates different Heun parameter sets by a beta-weighted integral transform. Its stated strict hypotheses Re γ > Re α > 0 (or the analogous condition with β) do not directly cover the all-one parameters of this manuscript. This does not rule out other integral relations or limiting arguments. His application to the spectral problem, (4.1)–(4.2), p. 693, with (4.7)–(4.8), p. 696, has parameters (1/2,1/2;1,0,1), and regularity at zero and vanishing at one. Its Hilbert weight, already given on p. 689 and in (4.13), p. 698, is (1−x)⁻¹. Theorem 2, p. 699, and Theorem 3, pp. 701–702 establish orthogonality/norm and completeness respectively.

Write m for his squared elliptic modulus. The spectral operator with the positive-eigenvalue convention is `w⁻¹[−(a y′)′+(m/4)y]`, with `a=x(1−mx)`, `w=(1−x)⁻¹`. By contrast, after the reflection and reparameterization m=k/(1+k) in §2 of the present paper, its rescaled operator has principal coefficient `p=x(1−x)(1−mx)`, potential `−mx`, ordinary Lebesgue measure and zero flux at both ends. Valent also treats reflection and negative transformed parameters; their sign difference alone is not a distinction. Conjugating his operator by the natural weight-removing map `y=√(1−x)f` gives principal coefficient `p` but potential `Q=(1−2mx)/2+x(1−mx)/[4(1−x)]+m(1−x)/4`. This follows by the product rule, and `(1−x)Q→(1−m)/4` at the right endpoint. For 0<m<1 it is unbounded there, unlike `−mx`. Also the absolute local exponent differences are {0,0,0,1} and {0,0,0,0}, respectively, which are invariant under Möbius changes and power gauges. This comparison excludes those identifications, not possible nonlocal transformations.

Valent's explicitly solved spectrum (4.4), p. 694, eigenfunction summations (4.6), p. 695, and norm calculation (4.14), p. 699, are not evaluations of the specific trace (2.2)–(2.3) in this paper. No corresponding identification of its logarithmic coefficient, the restricted Bernoulli-band recurrence (5.1), or the strict positivity of every admissible mixed coefficient in Theorem 1.1 was located in the full 1986 paper, nor a direct deduction of those results. This is a limited comparison and not a priority determination. The standard Hilbert–Schmidt trace identity, classical transform family, known spectral mechanisms, and spin-polynomial results retain their prior attribution.

A close methodological comparison is B. Shapiro, [Van Vleck spectra of high-order Heun operators](https://doi.org/10.1007/s13324-026-01290-8), also [arXiv:2607.02700](https://arxiv.org/abs/2607.02700). The abstract and indexed journal passages from §3 were accessible, including the finite-band determinant and lower-degree exclusion. The whole text was not available here. The reported limiting moments concern large polynomial degree and a fixed differential operator. The present finite quotient has coefficients depending on the dimension and retains all subleading powers. For example adding a constant to a normalized degree polynomial leaves its top coefficient unchanged in positive degree and changes its value at zero. A leading-order universality argument cannot by itself fix the required value. Closed walks and constant-term methods are established techniques.

The [Darrow–Chen–Zitzewitz manuscript](https://arxiv.org/abs/2412.07932v4) was available as a 38-page preprint dated December 2026 in the retrieved version. Its introduction and monodromy problem concern large accessory parameters with global single-valuedness conditions on a punctured surface. The lattice asymptotics concern that problem. The real interval test here imposes two flux limits and requires all moments including low orders. An asymptotic lattice statement alone cannot determine those moments. Even changing one spectral weight at a fixed low mode changes the sum without changing large-parameter asymptotics. No claim of that paper is needed in the proof.

[Baerman, Bonori, Ravazzini and Teschner](https://arxiv.org/abs/2612.11899) address inverse monodromy, using a nonlinear integral equation for Floquet data. [Idiong](https://arxiv.org/abs/2609.24807) considers accessory spectra. For these two, indexed records and summaries were available, not the full manuscripts in the retrieval environment. One should compare the exact spectral measure and boundary conditions before applying any of these developments. No independent certification or publication status is presumed. This search did not supply a replacement for the finite-rank trace argument or establish absence of a prior evaluation.

The following detailed recurrence comparison concerns the arguments and leading-spin deduction in the present paper.


## Prior work on the formal coordinate, recurrence and finite-spin interpretation

Targeted literature search dated 27 December 2026, covering the recurrence and finite-spin arguments in §§4–6. The conclusions distinguish published statements from deductions made in this review. The search used public web and arXiv literature indexes and examined the sources listed below. It cannot establish priority.

**Assessment.** The radial commutator has an exact antecedent in generalized hypervirial identities. The leading coefficient in $z=1-N^2$ also follows by a short argument from Grosset and Veselov. Those observations narrow the case for originality. The strongest candidates are the identification of the continued value with the logarithmic coefficient for the specific kernel, the use of the restricted Bernoulli trace to justify the recurrence, and the resulting full coefficientwise positivity. The search found no source stating that combination or deriving all its mixed coefficients directly. The present paper acknowledges the top polynomials and their reflection law.

## An exact hypervirial antecedent

G.-H. Sun and S.-H. Dong, [Explicit Relations of Physical Potentials Through Generalized Hypervirial and Kramers’ Recurrence Relations](https://doi.org/10.1088/0253-6102/63/6/682), *Communications in Theoretical Physics* **63** (2015), 682–686. [Journal PDF](https://ctp.itp.ac.cn/CN/PDF/16586) examined, especially §2, p. 683, equations (2), (7), (8) and (10). Equations (7)–(8) give the stronger comparison because they are operator identities. The paper reviews earlier work in its references [26]–[27]. Earlier related work includes S.-H. Dong and M. Lozada-Cassou, [Generalized hypervirial and recurrence relations for radial matrix elements in arbitrary dimensions](https://doi.org/10.1142/S0217732305016609), checked at abstract and metadata level only. This audit does not assign first historical priority to the 2015 paper.

Here is the precise dictionary, derived in this review. Write the radial variable as t, let w = t², and take equal angular indices zero. Set

$$
D=2-2M,\qquad \kappa=2r+2,\qquad z=1-4M^2,\qquad U(t)=-2zV(t^2).
$$

Sun and Dong's radial Hamiltonian becomes
$$
H=-\tfrac12\left(\partial_t^2+(D-1)t^{-1}\partial_t\right)+U(t)=-2L_M.
$$
The angular difference term in (7) vanishes. After cancellation in (8) the last coefficient is
$$
\eta=\tfrac{\kappa}{4}(\kappa-2)(D-\kappa)(D-4+\kappa)
=-2\kappa r(r^2-M^2).
$$
Since $[L_M,w^{r+1}]=\kappa A_r$, the double commutator on their left is $4\kappa[L_M,A_r]$. Dividing by $4\kappa$ gives exactly
$$
[L_M,A_r]=\tfrac{2r+1}{2}\{L_M,w^r\}
-\tfrac{r(r^2-M^2)}{2}w^{r-1}
-z\sum_{\ell\ge0}(2r+1+\ell)v_\ell w^{r+\ell}.
$$
At r = 0 take the equal-angular-index simplification before substituting κ = 2, or verify this instance by direct differentiation. The potentially negative power drops out. This is the commutator of §6, including its constants. Taking M = 0 and a cyclic functional yields the weights of §5.

Here D is a formal parameter. Negative or zero D is legitimate in the simplified polynomial differential identity. No radial Hilbert space in those dimensions is required. A bound-state expectation formula alone would leave the domain and boundary terms unresolved. The present paper supplies the missing cyclic functionals on a finite quotient and on polynomial bands, their initial values, and their identification with the desired trace. Those ingredients do not follow from (10).

For comparison, D. Berenstein and G. Hulsey, [Bootstrapping Simple QM Systems](https://arxiv.org/abs/2108.08757), §2.1, (2.3), give the one-dimensional moment recursion. Their [Anomalous bootstrap on the half-line](https://doi.org/10.1103/PhysRevD.106.045029), *Physical Review D* **106** (2022), 045029, explains the role of endpoint terms. Both arXiv PDFs were consulted, the [second](https://arxiv.org/abs/2206.01765) in its introductory discussion.

## Classical ingredients in the change of coordinate

The [NIST DLMF §23.9, equations (2), (4), (5)](https://dlmf.nist.gov/23.9) and [§23.10, equation (7)](https://dlmf.nist.gov/23.10#E7) were checked directly. These are the specific DLMF sources used in RC4. With $g_2=4u$, $g_3=4v$, the DLMF coefficient indexed by $\ell+1$ is exactly the present paper’s $c_\ell$. The rational expression $-2T+Q^2/(4P)$ is the Weierstrass duplication formula. Equivalently,
$$
V(t^2)=d/3+\tfrac14\left(\wp(2t;4u,4v)-1/(4t^2)\right).
$$
This identifies the series and its positive recursion. The present paper separately proves the formal substitution and the passage through the restricted cyclic rule.

The regularization also explains the half-integral Lamé setting. In $L_M$, conjugate by writing the new dependent variable as $t^{1/2-M}$ times the old one. The inverse-square terms cancel. In the variable $x=2t$, the conjugate of $-L_M$ is $-\partial_x^2+s(s+1)\wp(x)-zd/3$ with $s=M-1/2$. F. Beukers, [Algebraic solutions of the Lamé equation](https://doi.org/10.4064/bc58-0-3), *Banach Center Publications* **58** (2002), 37–43, Theorem 2.1 on p. 39, gives the classical degree-M Brioschi–Halphén obstruction to logarithmic solutions. The journal text was checked. That result concerns the local resonance condition. The review did not verify a published identification with the exact normalized trace recurrence.

## What the quantum-top literature already gives

M.-P. Grosset and A. P. Veselov, [Lamé equation, quantum Euler top and elliptic Bernoulli polynomials](https://doi.org/10.1017/S0013091505001872), *Proceedings of the Edinburgh Mathematical Society* **51** (2008), 635–650. The journal text and [preprint](https://arxiv.org/abs/math-ph/0508068) were examined. Numbering here follows the journal.

- Theorems 3.1 and 3.2 give polynomiality, reflection about $s=-1/2$, divisibility and lemniscatic vanishing. Once the axes are identified, the normalized even polynomial in $N=2s+1$ and the formula with one half of the spin derivative at $s=-1/2$ follow immediately. The equality to the kernel coefficient still requires the identification.
- Theorem 4.1 and (4.3)–(4.5) compute the same trace polynomials by local difference-equation densities and Bernoulli summation. Theorem 5.1 reconstructs spectral polynomial coefficients. Neither argument presents the positive triangular recurrence in the present paper.
- Theorem 3.3, (3.4), already determines the leading term in spin. **Strict positivity in the highest power of z alone** follows from it, as shown next.

Write $d=a-b$, $e=ab$ and $z=1-N^2$. The constant Laurent coefficient in (3.4) is an angular average. Scaling the integration variable by s gives the uniform sphere average of the quadratic form with principal coefficients $(-d,-d+b,-d-a)$. Division by N and conversion from $s^{2j}$ to $z^j$ give
$$
[z^j]W_j=4^{-j}\,\mathbb E\big[(dX_1^2+(d-b)X_2^2+(d+a)X_3^2)^j\big],
$$
where X is uniform on the unit sphere in three dimensions. For the quadratic form Q inside this expectation, elementary spherical moments give
$$
\sum_{j\ge0}\frac{(3/2)_j}{j!}\,\mathbb E[Q^j]t^j
=\frac{1}{\sqrt{(1-dt)((1-dt)(1-2dt)-et^2)}}
=\sum_{h\ge0}\frac{\binom{2h}{h}(et^2)^h}
{4^h(1-dt)^{h+1}(1-2dt)^{h+1/2}}.
$$
Here $(q)_j$ denotes the rising factorial. The first equality follows by expanding with $\mathbb E\prod_i X_i^{2n_i}=\prod_i(1/2)_{n_i}/(3/2)_{\sum n_i}$. Each admissible mixed monomial occurs strictly positively. The sphere calculation is a deduction in this review from (3.4). It leaves the lower powers of z undetermined and therefore does not by itself imply positivity at z = 1, the value required for $B_j$.

A separate paper by the same authors, [Elliptic Faulhaber polynomials and Lamé densities of states](https://doi.org/10.1155/IMRN/2006/62120), *IMRN* (2006), 62120, concerns elliptic period integrals. The [preprint](https://arxiv.org/abs/math-ph/0508066), Proposition 2, Corollary 1, Proposition 4 and §7, contains positive coefficient statements for powers of elliptic functions and sign conjectures for other families. Their 2008 paper also distinguishes the families. The search found no direct inference from those period-integral results to the finite-spin mixed positivity theorem.

## Search limits and recommended attribution

Searches included elliptic Bernoulli and Faulhaber polynomials, Lamé spectral polynomials and Brioschi–Halphen determinants, quantum asymmetric top moments, and radial hypervirial recurrences. Searches with 2026 date terms also returned earlier papers. The 2026 records [Idiong, arXiv:2609.24807](https://arxiv.org/abs/2609.24807) and [Kuo and Liang, arXiv:2608.22243](https://arxiv.org/abs/2608.22243) were screened at indexed abstract level only. They describe accessory spectra or monodromy. No conclusion about every formula in those preprints is warranted. This was not a complete citation-chain or subscription database search.

## Additional precise literature pointers

The classical Lambe–Ward specialization is in [El-Jaick and Figueiredo](https://arxiv.org/abs/1002.4559v3), §2.3, (35a). The common spectral basis and relevant spectral properties are in [Ruijsenaars](https://arxiv.org/abs/0904.3250), Theorems 2.4 and 2.5. Related Valent integral transforms are also discussed in [math/9307204](https://arxiv.org/abs/math/9307204), §2 (9), and [math-ph/0512006](https://arxiv.org/abs/math-ph/0512006), (27). These comparisons support established transform and spectral machinery, not the proposed coefficient evaluation. Shapiro's [arXiv:2607.02700](https://arxiv.org/abs/2607.02700), Theorems 2 and 6 and Proposition 1, concerns a related finite-band determinant and large-polynomial-degree normalized-moment setting. No direct overlap was identified in these reviewed statements; this is not an exhaustive assessment of the work.
