# Elligator Prime and Resolution of the `j = 0` Prime-Order Gap (Lean 4)

A complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) formalization proving nine theorems on injective, explicitly invertible encodings to elliptic curves without rational torsion assumptions, in relation to Mojtaba Fadavi and David Jao, *Elligator Prime: Injective Encodings to Elliptic Curves Without Torsion Assumptions* ([IACR ePrint 2026/3058](https://eprint.iacr.org/2026/3058)).

Of the nine compared theorems in [`Challenge.lean`](Challenge.lean):
- **Three formalize the characteristic $p > 3$ theorems of ePrint 2026/3058** (Theorems 1–3: the four-branch principle and decoder of Theorem 6 & Proposition 7; Case I irreducible cubic of Lemmas 8–9 & Theorem 10; and Case II nonzero rational root of Lemmas 11–12 & Theorem 13);
- **Six are original theorems** (Theorems 4–9) analyzing and resolving the two `Open` rows in Table 2 of ePrint 2026/3058 ($j = 0$ with $-b$ a non-cube, and $j = 1728$ with $-a$ a nonsquare and $-1$ a square): a universal finite-branch Möbius no-go theorem at $j = 0$, a sharp 2-torsion stabilization boundary plus a degree-$\le 2$ witness over $\mathbb{F}_7$, a 4-branch Möbius no-go and 6-branch Möbius separation witness at $j = 1728$, a closed-form CM 3-isogeny $\psi : E_{0,b} \to E'$ ($j(E') = -12288000$) and its dual $\hat\psi$, universal odd-degree isogeny transport, and kernel-checked curve arithmetic plus certified `j = 0` encodings on `secp256k1`, Pallas, and Vesta (conditional on primality of $p$ and $\#E(\mathbb{F}_p) = r$) alongside BLS12-381 arithmetic checks.

## Summary of Compared Theorems

| # | Lean Declaration (`Solution.lean`) | Provenance | Formalized Statement |
|---|---|---|---|
| 1 | `ElligatorPrimeJ0.four_branch_principle_and_inversion` | **Formalizes** ePrint 2026/3058 Thm 6 & Prop 7 | Over any finite field $K$ ($\operatorname{char} K \neq 2, 3$) with sign selector $\mathrm{sgn}$ ($\mathrm{sgn}(-y) = !\mathrm{sgn}(y)$ for $y \neq 0$), involution $\sigma$ on $T$, and injective branches $X_A, X_B$ whose four cubic values are nonzero with Legendre product $-1$: proves `fourBranchEnc` lands on $y^2 = x^3 + ax + b$ with $y \neq 0$, has exact 2-element fibres $\{t, \sigma(t)\}$, is injective on every $\sigma$-transversal $B \subseteq T$, and is inverted exactly by `fourBranchDec`. |
| 2 | `ElligatorPrimeJ0.elligator_prime_case1_irreducible` | **Formalizes** ePrint 2026/3058 Lemmas 8–9, Thm 10 | Over any finite field $K$ ($\operatorname{char} K > 3$) with $a \neq 0$ and $g(X) = X^3 + aX + b$ irreducible: proves existence and uniqueness up to scaling of the non-affine Frobenius Möbius 3-cycle $\rho(x) = (\alpha x + \beta)/(\gamma x + \eta)$ permuting the roots of $g$ in $K[X]/\langle g\rangle$ with $(\gamma X + \eta)^3 g(\rho(X)) = c\,g(X)$; proves the 4-branch odd-parity identity on $T$ and $\{0, \infty\}$; and proves `epPt`/`epDecPt` form an injective, explicitly invertible encoding on $\{t \mid \mathrm{IsSquare}\,t\}$ of exact image cardinality $(|K| + 1)/2$. |
| 3 | `ElligatorPrimeJ0.elligator_prime_case2_reducible` | **Formalizes** ePrint 2026/3058 Lemmas 11–12, Thm 13 | Over any finite field $K$ ($\operatorname{char} K > 3$) with $4a^3 + 27b^2 \neq 0$ and nonzero root $r$ of $g(x) = x^3 + ax + b$: sets $\nu = 3r^2 + a \neq 0$ and $\rho_{p,r}(x) = (-ax + r(3r^2 + 2a))/(3rx + a)$, proves $\rho_{p,r}$ is a non-affine Möbius involution fixing $r$ and swapping the other two roots with $(3rx + a)^3 g(\rho_{p,r}(x)) = -\nu^3 g(x)$, proves the 4-branch odd-parity identity, and proves `epPt`/`epDecPt` form an injective, explicitly invertible encoding of exact image cardinality $(|K| + 1)/2$ (handling $\mathcal{O}$, $\{0, \infty\}$, and 2-torsion orbits). |
| 4 | `ElligatorPrimeJ0.j0_universal_mobius_nogo` | **Original** | Over **any** field $K$ ($\operatorname{char} K \neq 2, 3$) and any $b \in K$ such that $\forall x \in K,\, x^3 + b \neq 0$ ($-b$ not a cube): for **every** $m \in \mathbb{N}$ and every $m$-tuple of non-constant Möbius maps $M_i \in \mathrm{PGL}_2(K)$, if $\prod_{i < m} (M_i(X)^3 + b) = c\,R(X)^2$ in $K(X)$, then $c$ is a square in $K$. *(Universal finite-branch Möbius obstruction for the $j = 0$ `Open` row of ePrint 2026/3058 Table 2.)* |
| 5 | `ElligatorPrimeJ0.j0_sharp_2torsion_boundary_and_deg2_witness` | **Original** | **(i)** Over any field $K$ ($\operatorname{char} K \neq 2, 3$, $b \neq 0$), a non-affine Möbius map stabilizes $X^3 + b$ **iff** $-b$ is a cube in $K$. **(ii)** Verified 7-branch degree-$\le 2$ rational odd-parity witness over $\mathbb{F}_7$ for $y^2 = x^3 + 2$ ($-2$ non-cube, $6 = -1$ nonsquare), proving Theorem 4's obstruction is strictly Möbius-specific. |
| 6 | `ElligatorPrimeJ0.j1728_4mobius_nogo_and_6mobius_separation` | **Original** | Classifies the $j = 1728$ `Open` row of Table 2: **(i)** over **any** field $K$ ($\operatorname{char} K \neq 2$) with $a \neq 0$, $-a$ nonsquare, and $-1$ square, for every $m \le 4$ and every $m$-tuple $M_i \in \mathrm{PGL}_2(K)$, $\prod_{i < m} (M_i(X)^3 + a M_i(X)) = c\,R(X)^2$ in $K(X)$ forces $c$ to be a square; **(ii)** verified 6-branch Möbius odd-parity witness over $\mathbb{F}_5$ for $y^2 = x^3 + 2x$ ($c = 3$ nonsquare), showing a sharp separation between $m \le 4$ and $m = 6$ (and contrasting with $j = 0$, where all finite $m$ fail). |
| 7 | `ElligatorPrimeJ0.universal_cm_3isogeny_j0` | **Original** | Over **any** field $K$ with $\operatorname{char} K \notin \{2, 3, 5, 11, 23\}$ and $b, x_0 \in K$ with $b \neq 0$, $x_0^3 = -4b$: proves $E' : y^2 = x^3 - 30x_0^2 x + 253b$ has $\Delta(E') = -16\cdot 243\,b^2 \neq 0$, $j(E') = -12288000$, $c_4(E') \neq 0$, $c_6(E') \neq 0$; constructs the closed-form Vélu 3-isogeny $\psi : E_{0,b} \to E'$ (kernel $x = x_0$) and its dual $\hat\psi : E' \to E_{0,b}$ (kernel $x = -3x_0$); and proves curve preservation, exact kernels, group homomorphism laws on `WeierstrassCurve.Affine.Point`, and $\hat\psi \circ \psi = [3]$, $\psi \circ \hat\psi = [3]$. |
| 8 | `ElligatorPrimeJ0.universal_odd_isogeny_transport_bijection` | **Original** | For any finite additive abelian groups $G', G$ of equal order $N$ and homomorphisms $\varphi : G' \to^+ G$, $\hat\varphi : G \to^+ G'$ with $\hat\varphi \circ \varphi = [d]$, $\varphi \circ \hat\varphi = [d]$, $\gcd(d, N) = 1$, and $d \cdot d_{\mathrm{inv}} \equiv 1 \pmod N$: proves $\varphi$ is bijective with explicit inverse $y \mapsto \hat\varphi(d_{\mathrm{inv}} \cdot y)$, transporting any injective, explicitly invertible encoding on $G'$ to $G$ with preserved image cardinality. |
| 9 | `ElligatorPrimeJ0.secp256k1_pallas_vesta_bls12381_encodings` | **Original** | Kernel-checked arithmetic (`decide +kernel` via verified `pmod`) for `secp256k1`, Pallas, Vesta, and BLS12-381, plus certified `j = 0` encodings `J0Certified` (image cardinality $(p + 1)/2$) on `secp256k1`, Pallas, and Vesta **explicitly conditional** on `[Fact p.Prime]` and `Nat.card (swc 0 b).Point = r`. For BLS12-381, proves the six arithmetic facts distinguishing `Nat.Coprime 11 blsR` (bijective on $G_1 = E[r]$) from `11 ∣ blsH` (non-bijective on the full curve $E'(\mathbb{F}_p)$ of order $h\cdot r$), plus $(-16)^{(p-1)/3} \not\equiv 1 \pmod p$ and nonsingularity with $A'B' \neq 0$ of the RFC 9380 11-isogenous curve. *(Primality of $p$, group orders $\#E(\mathbb{F}_p) = r$, and the BLS12-381 11-isogeny map itself are not formalized.)* |

## Repository Structure

- [`Challenge.lean`](Challenge.lean) — Self-contained Mathlib-only specification (298 lines, 20.9 KiB, `module` header, zero custom `structure`/`inductive`/`class`) stating all nine theorems.
- [`Solution.lean`](Solution.lean) — Top-level entry point restating and proving all nine theorems without placeholders (179 lines).
- `ElligatorPrimeJ0/` (16 modules, 4,503 lines total):
  - [`Defs.lean`](ElligatorPrimeJ0/Defs.lean) (150 lines) — Core definitions mirrored verbatim from `Challenge.lean`.
  - [`FourBranch.lean`](ElligatorPrimeJ0/FourBranch.lean) (228 lines) — Proof of Theorem 1 (four-branch principle and Proposition 7 inversion).
  - [`Encoding.lean`](ElligatorPrimeJ0/Encoding.lean) (382 lines) — Shared Elligator Prime encoding/decoding engine on `WeierstrassCurve.Affine.Point` with exact image cardinality $(q+1)/2$.
  - [`CaseOne.lean`](ElligatorPrimeJ0/CaseOne.lean) (362 lines) — Proof of Theorem 2 (Frobenius Möbius 3-cycle in `AdjoinRoot (gpoly a b)` and Case I encoding).
  - [`CaseTwo.lean`](ElligatorPrimeJ0/CaseTwo.lean) (147 lines) — Proof of Theorem 3 (explicit involution $\rho_{p,r}$ and Case II encoding).
  - [`NoGoJ0.lean`](ElligatorPrimeJ0/NoGoJ0.lean) (372 lines) — Proof of Theorem 4 (partner lemma, binary cubic rotation lemma, strong induction).
  - [`Boundary.lean`](ElligatorPrimeJ0/Boundary.lean) (108 lines) — Proofs of Theorem 5 and Theorem 6(ii) (sharp $j = 0$ boundary and $\mathbb{F}_7$, $\mathbb{F}_5$ polynomial witnesses).
  - [`NoGoJ1728.lean`](ElligatorPrimeJ0/NoGoJ1728.lean) (1,315 lines) — Proof of Theorem 6(i) ($K[X]$ lift, irreducible quadratic pairing, similitude lemma, square-free quartic proportionality, and Klein four-group binary quartic matching).
  - [`VeluFramework.lean`](ElligatorPrimeJ0/VeluFramework.lean) (262 lines) — Generic additivity criterion `additive_of_lines` from collinear triples on short Weierstrass curves.
  - [`IsoCerts.lean`](ElligatorPrimeJ0/IsoCerts.lean) (260 lines) — Machine-generated Gröbner-certified polynomial identities for $\psi$ and $\hat\psi$.
  - [`Isogeny.lean`](ElligatorPrimeJ0/Isogeny.lean) (202 lines) — Invariants ($\Delta, c_4, c_6, j$), evaluation, and additivity of $\psi$ and $\hat\psi$.
  - [`Triple.lean`](ElligatorPrimeJ0/Triple.lean) (198 lines) — Closed-form tripling $3 \bullet P$ and certified composite identities $\hat\psi \circ \psi = [3]$, $\psi \circ \hat\psi = [3]$.
  - [`Iso7.lean`](ElligatorPrimeJ0/Iso7.lean) (184 lines) — Exact kernels, composition laws, and assembly of Theorem 7.
  - [`Transport.lean`](ElligatorPrimeJ0/Transport.lean) (54 lines) — Proof of Theorem 8 (odd-degree isogeny transport bijection).
  - [`Arith.lean`](ElligatorPrimeJ0/Arith.lean) (74 lines) — Verified fuel-bounded modular exponentiation `pmod` and kernel-checked arithmetic conjuncts of Theorem 9.
  - [`Cert9.lean`](ElligatorPrimeJ0/Cert9.lean) (205 lines) — Generic `j0cert_of` builder and conditional certified encodings for `secp256k1`, Pallas, and Vesta.
- `scripts/` — Reproducible SymPy certificate generators (`isogeny_certs_*.py`, `triple_*.py`, `composite_*.py`), `Solution.lean` generator (`gen_solution.py`), and exhaustive finite-field check for Theorem 6(i) (`bruteforce_thm6i.py`).
- [`PAPER.md`](PAPER.md) — Complete mathematical write-up of all nine theorems, proofs, scope boundaries, and references.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json) — Palomar verification, metadata, and citation manifests.

## Local Verification

Requirements: Lean 4 `v4.35.0` (installed via `elan`).

```bash
# 1. Fetch prebuilt Mathlib oleans and build all targets
lake exe cache get
lake build

# 2. Local Comparator pre-check
lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox
```

All nine compared declarations compile cleanly under Lean `v4.35.0` (`lake build` exits 0 with 0 errors and 0 warnings), depend strictly on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]` (`#print axioms`), contain 0 `sorry`, 0 `admit`, 0 `axiom`, and 0 `native_decide` outside `Challenge.lean`, and passed a local pre-submission check with `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` (printing `Your solution is okay!` across all six locally invoked checkers: Lean paranoid kernel, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, and Lean default kernel; this local check is separate from any Palomar Registry verification).

## Methodology & Verification

Problem formulation, theorem specification, literature alignment, and final technical review were led by Saurabh Kumar, using AI-assisted Lean 4 proving and audit tools (Claude Code / Opus and Antigravity / Gemini) under author direction to explore proof strategies, draft formal proofs, generate algebraic certificates, and cross-check edge cases. All nine theorems are machine-checked in Lean 4 (`v4.35.0`) with zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and locally verified against `Challenge.lean` via multi-kernel `lake comparator --paranoid` (separate from any Palomar Registry verification).

## License

Licensed under the Apache License 2.0 ([LICENSE](LICENSE)).
