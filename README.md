# Positive mixed coefficients in weighted Heun traces

Research manuscript RC4 (literature revision), dated 27 December 2026. **Unrefereed research record for evaluation, not a peer-reviewed publication.**

Research initiated and directed by Kotaro Tanzawa. OpenAI ChatGPT (Codex) contributed substantially to mathematical discovery, derivations, proof development and criticism, formalization, computational verification, literature comparison and writing. Scholarly authorship and human verification responsibility are not yet determined. No affiliation or independent human referee endorsement is asserted. No new reuse licence is granted; third-party tools and dependencies retain their respective terms. They are not distributed here.

[Paper](paper/Paper_A_RC4.pdf) · [LaTeX](paper/Paper_A_RC4.tex) · [Proof map](PROOF_MAP.md) · [Formal interface](Lean/interface.txt) · [Verification](VERIFICATION.md) · [Citation and disclosures](CITATION.md)

Let $k>0$ be real and $j$ a nonnegative integer. On real or complex Lebesgue $L^2[0,1]$ put $P=x(1-x)(1+kx)$, $Hf=-(Pf')'+kxf$ with zero endpoint fluxes, and $Kf(x)=\int_0^1 f(y)/(1+kxy)\,dy$. The manuscript establishes

$$
k\operatorname{Tr}(H^j K^2)=A_j(k)+\log(1+k)\sum_{0\le 2h\le j}b_{j,h}(k-1)^{j-2h}k^h.
$$

Every admissible $b_{j,h}$ is a strictly positive rational number. For positive real algebraic $k$, rationality holds exactly when $k=1$ and $j$ is odd, and the remaining values in that algebraic range are transcendental. See Theorem 1.1 for the exact statement and definitions. No classification is asserted for transcendental parameters.

The classical Heun transform and spectral mechanism, quantum-top trace polynomiality, reflection, special vanishing and highest-degree positivity, and generalized hypervirial identities have established antecedents. The proposed contributions concern the logarithmic coefficient of this particular continuous trace, the restricted Bernoulli-band recurrence and full mixed-coefficient positivity. [Related work](PRIOR_ART.md) includes a full-text comparison with Valent (1986) and a careful distinction from Grosset–Veselov. Historical priority remains unresolved.

## Reading and reproducing

The [operator domain](Lean/DomainEquiv.lean), [natural powers](Lean/PowerGraph.lean), [trace graph](Lean/STrace.lean), and [basis-independent theorem](Lean/IdealMain.lean) give the formal route. The [formal interface](Lean/interface.txt), [all 599 designated statement types](Lean/statements.txt), [axiom reports](Lean/axioms.txt), [proof map](PROOF_MAP.md), [boundary conditions and scope](BOUNDARIES.md) and [elliptic normalization](ELLIPTIC.md) specify the mathematical and verification limits.

Verify the archive digest if provided, extract into a fresh directory, verify the manifest and inspect the scripts. With standard-library Python, a complete pdfLaTeX distribution and the pinned Lean environment as applicable, run from this directory:

```sh
sha256sum -c SHA256SUMS
(cd checks && sh check.sh)
(cd paper && sh build.sh)
(cd Lean && python3 -B setup.py && sh cache.sh && sh check.sh && python3 -B audit.py)
(cd Lean && WITH_LEAN4LEAN=1 sh replay_export.sh)
```

The first three commands need no network; TeX byte comparisons require the recorded compatible TeX and font environment. Other TeX distributions may produce byte differences; the build script supports a new output path. The Lean setup retrieves only pinned upstream dependencies and cache files; no project file is uploaded. See [Lean instructions](Lean/README.md) for toolchain, dependency and checker requirements. The optional [elliptic diagnostic](checks/README.md) has a separate floating-point component.

Earlier source-level builds and exported-proof checks apply to the unchanged mathematical sources. The literature-only revision was also verified by exact finite checks, structural Lean checks and repeat PDF builds. A wholly fresh Lean toolchain/dependency build is not claimed for the literature revision. Machine-checking the stated declarations does not settle human interpretation, correspondence of definitions, completeness of paper-only arguments or novelty. The 599 designated checks include auxiliary results and do not mean 599 discoveries. No peer review, DOI, academic authorship or publication-date claim is implied by the manuscript date.
