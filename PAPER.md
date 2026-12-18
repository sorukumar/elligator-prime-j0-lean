# Elligator Prime Formalization and Isogeny Transport for `secp256k1`, Pallas, and Vesta

**Author:** Saurabh Kumar (ORCID: 0009-0004-7944-3492)  
**Lean 4 Formalization:** `elligator-prime-j0-lean` (Lean `v4.35.0` + Mathlib)

---

## Abstract

In *Elligator Prime: Injective Encodings to Elliptic Curves Without Torsion Assumptions* ([IACR ePrint 2026/3058](https://eprint.iacr.org/2026/3058), 2026), Mojtaba Fadavi and David Jao introduce a four-branch odd-parity framework that constructs injective, explicitly invertible encodings of cardinality $(q+1)/2$ into elliptic curves over $\mathbb{F}_q$ without requiring rational torsion points of small order. In characteristic $p > 3$, Elligator Prime covers every elliptic curve with $j(E) \notin \{0, 1728\}$ as well as those $j \in \{0, 1728\}$ curves admitting a nonzero rational $2$-torsion point, leaving exactly **two open families** in Table 2 of Section 7:
1. $j = 0$ ($y^2 = x^3 + b$) with $-b \notin (\mathbb{F}_q^\times)^3$ (which requires $q \equiv 1 \pmod 3$ and includes `secp256k1`, Pallas, Vesta, and BLS12-381); and
2. $j = 1728$ ($y^2 = x^3 + ax$) with $\chi(-a) = -1$ and $q \equiv 1 \pmod 4$ (i.e., $-a$ nonsquare and $-1$ square).

This work delivers a complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) formalization of **nine theorems** — **three formalizations of the characteristic $p > 3$ theorems of ePrint 2026/3058** (Theorems 1–3) and **six additional theorems** (Theorems 4–9) establishing `K(X)` Möbius obstructions and witnesses for both open rows in Table 2, formally verifying the generic closed-form CM 3-isogeny formulas under $x_0^3 = -4b$ (extending the [RFC9380, §8.7 & Appendix E.1] `secp256k1` 3-isogeny precedent), and transporting invertible Elligator Prime encodings onto `secp256k1`, Pallas, and Vesta:

1. **Four-Branch Principle & Explicit Inversion (Theorem 1 — Formalizes ePrint 2026/3058 Thm 6 & Prop 7):** Encoding that is two-to-one onto its image on $y^2 = x^3 + ax + b$ (all outputs satisfy $y \neq 0$), with fibres $\{t, \sigma(t)\}$, injectivity on any $\sigma$-transversal $B$, and exact left-inverse sign-bit + branch-inverse decoder.
2. **Elligator Prime Case I: Irreducible Cubic (Theorem 2 — Formalizes ePrint 2026/3058 Lemmas 8–9 & Thm 10):** Existence and uniqueness up to scaling of the non-affine Frobenius Möbius 3-cycle $\rho$ for irreducible $g(X) = X^3 + aX + b$ ($a \neq 0$, $\operatorname{char} K > 3$), odd-parity identity on $T$ and $\{0, \infty\}$, and injective invertible encoding into `WeierstrassCurve.Affine.Point` of exact image cardinality $(|K|+1)/2$.
3. **Elligator Prime Case II: Nonzero Rational Root (Theorem 3 — Formalizes ePrint 2026/3058 Lemmas 11–12 & Thm 13):** Explicit non-affine Möbius involution $\rho_{p,r}$ fixing $r$ and swapping the other two roots of $g$, odd-parity identity for $t \notin \{0, 1, D\}$ when both pair-A cubic values are nonzero, and injective invertible encoding of image cardinality $(|K|+1)/2$ handling $t = 1 \mapsto \mathcal{O}$, $t = 0 \mapsto \{w + D, w + 1\}$, and root inputs $\mapsto (\theta, 0)$.
4. **Universal $j = 0$ Möbius No-Go (Theorem 4):** Over **any** field $K$ ($\operatorname{char} K \neq 2, 3$) and any $b \in K$ with $-b \notin (K^\times)^3$, **no** finite family of $m$ Möbius branches $M_i \in \mathrm{PGL}_2(K)$ satisfies $\prod_{i < m}(M_i(X)^3 + b) = c\,R(X)^2$ in $K(X)$ with nonsquare $c$.
5. **Sharp $j = 0$ Stabilization Boundary & Degree-$\le 2$ Witness (Theorem 5):** A non-affine Möbius map stabilizes $X^3 + b$ iff $-b$ is a cube; conversely, a verified 7-branch degree-$\le 2$ rational odd-parity polynomial witness exists for $y^2 = x^3 + 2$ over $\mathbb{F}_7$ ($-2$ non-cube).
6. **$j = 1728$ Four-Branch $K(X)$ Identity Obstruction & Six-Branch Polynomial Witness (Theorem 6):** Over **any** field $K$ ($\operatorname{char} K \neq 2$) with $a \neq 0$, $-a$ nonsquare, and $-1$ square, no $m \le 4$ Möbius branches satisfy $\prod_{i < m}(M_i(X)^3 + a M_i(X)) = c\,R(X)^2$ in $K(X)$ with nonsquare $c$ (leaving pointwise quadratic-character constructions open); at $m = 6$, one explicit 6-branch Möbius odd-parity polynomial identity is certified over $\mathbb{F}_5$ for $y^2 = x^3 + 2x$ ($c = 3$ nonsquare), without a controlled-fibre encoding.
7. **Generic Closed-Form CM 3-Isogeny Verification (Theorem 7):** Extending the `secp256k1` 3-isogeny precedent in [RFC9380, §8.7 & Appendix E.1], over **any** field $K$ with $\operatorname{char} K \notin \{2, 3, 5, 11, 23\}$ and $b, x_0 \in K$ with $b \neq 0$ and $x_0^3 = -4b$, verifies $E' : y^2 = x^3 - 30 x_0^2 x + 253 b$ has $\Delta(E') = -16\cdot 243\,b^2 \neq 0$ and $j(E') = -12288000 \notin \{0, 1728\}$, and proves that the generic Vélu 3-isogeny $\psi : E_{0,b} \to E'$ and dual $\hat\psi : E' \to E_{0,b}$ are group homomorphisms on `WeierstrassCurve.Affine.Point` with exact kernels $\{x = x_0\}$, $\{x = -3x_0\}$ and $\hat\psi \circ \psi = [3]$, $\psi \circ \hat\psi = [3]$.
8. **Odd-Degree Isogeny Transport (Theorem 8):** Any pair of finite abelian group homomorphisms $\varphi : G' \to^+ G$, $\hat\varphi : G \to^+ G'$ of equal cardinality $N$ with $\hat\varphi \circ \varphi = [d]$, $\varphi \circ \hat\varphi = [d]$, $\gcd(d, N) = 1$, and $d \cdot d_{\mathrm{inv}} \equiv 1 \pmod N$ makes $\varphi$ a bijection with inverse $y \mapsto \hat\varphi(d_{\mathrm{inv}} \cdot y)$, transporting injective, explicitly invertible encodings while preserving image cardinality.
9. **Real-World Curve Instantiations & BLS12-381 Arithmetic Checks (Theorem 9):** Kernel-checked big-integer arithmetic for `secp256k1`, Pallas, Vesta, and BLS12-381, yielding certified injective encodings of image size $(p+1)/2$ strictly on `secp256k1`, Pallas, and Vesta **conditional** on primality of $p$ and $\#E(\mathbb{F}_p) = r$ (using explicit $x_0$ with $x_0^3 = -4b$; note that general prime-order $j = 0$ curves need not have $-4b$ a cube, e.g., $y^2 = x^3 + 3$ over $\mathbb{F}_7$), while checking for BLS12-381 the six arithmetic facts $\gcd(11, r_{\mathrm{BLS}}) = 1$, $11 \mid h_{\mathrm{BLS}}$, $(-16)^{(p-1)/3} \not\equiv 1 \pmod p$, and $A', B', 4A'^3 + 27B'^2 \not\equiv 0 \pmod p$.

---

## 1. Formalization of Elligator Prime (Theorems 1–3)

### 1.1 Theorem 1 (`ElligatorPrimeJ0.four_branch_principle_and_inversion`)
*Formalizes Fadavi–Jao [FJ26, Theorem 6 & Proposition 7].* Let $K$ be a finite field ($\operatorname{char} K \neq 2, 3$) with Legendre character $\chi = \texttt{quadraticChar}\;K$, cubic $g(x) = x^3 + ax + b$, sign selector $\mathrm{sgn} : K \to \mathrm{Bool}$ obeying $\mathrm{sgn}(-y) = !\mathrm{sgn}(y)$ for $y \neq 0$, subset $T \subseteq \iota$, fixed-point-free involution $\sigma : T \to T$, and injective maps $X_A, X_B : T \to K$ such that for all $t \in T$, all four values $g(X_A(t)), g(X_A(\sigma t)), g(X_B(t)), g(X_B(\sigma t))$ are nonzero and
$$\chi(g(X_A(t))) \cdot \chi(g(X_A(\sigma t))) \cdot \chi(g(X_B(t))) \cdot \chi(g(X_B(\sigma t))) = -1.$$
Then the four-branch map $e(t) = \texttt{fourBranchEnc}$ selects the unique pair whose two Legendre characters multiply to $-1$, picks the unique square abscissa within that pair, and assigns $y$-coordinate sign `false` for pair $A$ and `true` for pair $B$.

**Proof summary (`ElligatorPrimeJ0/FourBranch.lean`).** Since the product of the two pair-products is $-1$ and each pair-product lies in $\{1, -1\}$, exactly one pair has product $-1$, containing one square and one nonsquare. Because $\sigma$ swaps $(t, \sigma t)$, both $t$ and $\sigma t$ choose the same pair, abscissa, and sign bit, so $e(\sigma t) = e(t)$. Conversely, if $e(u) = e(t)$, the sign bit identifies whether $e(u)$ came from pair $A$ or pair $B$; injectivity of $X_A$ (resp. $X_B$) on $T$ then forces $u \in \{t, \sigma t\}$. Thus `fourBranchEnc` is two-to-one onto its image on $y^2 = x^3 + ax + b$ (with $y \neq 0$, missing $y = 0$ points), every fibre is $\{t, \sigma t\}$, restricting $e$ to any transversal $B \subseteq T$ is injective, and `fourBranchDec` recovers the unique preimage in $B$ and rejects points outside $e(B)$. $\square$

### 1.2 Theorem 2 (`ElligatorPrimeJ0.elligator_prime_case1_irreducible`)
*Formalizes Fadavi–Jao [FJ26, Lemmas 8–9 & Theorem 10].* Over a finite field $K$ ($\operatorname{char} K > 3$) of cardinality $q = |K|$, let $a \neq 0$ and let $g(X) = X^3 + aX + b \in K[X]$ be irreducible. Put $L = K[X]/\langle g \rangle$ and $\theta = \texttt{AdjoinRoot.root}\;g$.

**Proof summary (`ElligatorPrimeJ0/CaseOne.lean`, `ElligatorPrimeJ0/Encoding.lean`).**
1. *Frobenius Möbius 3-cycle:* Write $\theta^q = h_2 \theta^2 + h_1 \theta + h_0$ in the power basis $\{1, \theta, \theta^2\}$. Setting
   $$\alpha = h_2(h_0 - a h_2) - h_1^2, \quad \beta = -b h_2^2 - h_1 h_0, \quad \gamma = h_2, \quad \eta = -h_1$$
   yields $\alpha \theta + \beta = \theta^q(\gamma \theta + \eta)$ in $L$. Any solution with $\gamma = 0$ would force $\alpha \theta + \beta = \eta \theta^q$; using $a \neq 0$ and $\theta^q \neq \theta$ (from irreducibility of $g$), every solution with $\gamma = 0$ is identically zero. This simultaneously establishes $\gamma \neq 0$, uniqueness of $(\alpha, \beta, \gamma, \eta)$ up to $K$-scaling, $\alpha\eta - \beta\gamma \neq 0$, and the polynomial identity $(\gamma X + \eta)^3 g(\rho(X)) = c\,g(X)$ with $c = \alpha^3 + a\alpha\gamma^2 + b\gamma^3 \neq 0$. Applying the $K$-algebra Frobenius endomorphism $u \mapsto u^q$ cyclically maps $\theta \mapsto \theta^q \mapsto \theta^{q^2} \mapsto \theta$.
2. *Odd-parity identity & encoding:* For any nonsquare $D \in K^\times$, setting $w = -\eta/\gamma$ and $X_p(t) = w + (t - D)/(t - 1)$, we compute
   $$\gamma X_p(t) + \eta = \gamma \frac{t - D}{t - 1}, \qquad \gamma X_p(D/t) + \eta = \gamma \frac{D(t - 1)}{t - D},$$
   whose product is $\gamma^2 D$. Combining $(\gamma x + \eta)^3 g(\rho(x)) = c\,g(x)$ across $x_1 = X_p(t)$ and $x_2 = X_p(D/t)$ yields
   $$g(x_1)\,g(x_2)\,g(\rho(x_1))\,g(\rho(x_2)) = \frac{c^2\,g(x_1)^2\,g(x_2)^2}{(\gamma^2 D)^3} = D \cdot (\text{square}),$$
   so the product of the four Legendre symbols is $\chi(D) = -1$ on $K^\times \setminus \{1, D\}$ and analogously on $\{0, \infty\}$ ($x_1 = w + D$, $x_2 = w + 1$). The shared engine `Encoding.ep_encoding` then packages `epPt` and `epDecPt` over the square transversal $\{t \in K \mid \mathrm{IsSquare}\,t\}$ of exact size $(q+1)/2$, sending $t = 1 \mapsto \mathcal{O}$ and proving injectivity and exact inversion. $\square$

### 1.3 Theorem 3 (`ElligatorPrimeJ0.elligator_prime_case2_reducible`)
*Formalizes Fadavi–Jao [FJ26, Lemmas 11–12 & Theorem 13].* Over a finite field $K$ ($\operatorname{char} K > 3$), let $4a^3 + 27b^2 \neq 0$ and let $r \in K^\times$ satisfy $r^3 + ar + b = 0$. Define $\nu = 3r^2 + a$, $\alpha = -a$, $\beta = r(3r^2 + 2a)$, $\gamma = 3r$, $\eta = a$.

**Proof summary (`ElligatorPrimeJ0/CaseTwo.lean`, `ElligatorPrimeJ0/Encoding.lean`).**
Direct polynomial algebra establishes $\nu \neq 0$ (since $r$ is a simple root of $g$), $\gamma \neq 0$, $\alpha\eta - \beta\gamma = -\nu^2$, and $(\gamma X + a)^3 g(\rho(X)) = -\nu^3 g(X)$. Hence $\rho$ is a non-affine Möbius involution fixing $r$ and exchanging the other two roots of $g$. For $t \notin \{0, 1, D\}$ where both pair-A cubic values `wg a b (epX w D t)` and `wg a b (epX w D (D / t))` are nonzero, the same denominator-product identity gives Legendre product $\chi(D) = -1$. In `epEnc`, $t = 1$ maps to `none` ($\mathcal{O}$), $t = 0$ uses $\{w + D, w + 1\}$, and exceptional inputs hitting a root $\theta$ of $g$ in pair $A$ map directly to the nonsingular 2-torsion point $(\theta, 0) \in E(K)$ (note that at $t = 1$ or $t = D$, one `epX` branch hits $1$ where the rational formula has a pole; $y = 0$ distinguishes 2-torsion points from non-2-torsion outputs during decoding). `Encoding.ep_encoding` proves injectivity, exact inversion, and image cardinality $(q+1)/2$. $\square$

---

## 2. Classification of the Two Open Families (Theorems 4–6)

Table 2 of Fadavi–Jao [FJ26, §7] notes that Elligator Prime's 4-branch construction fails for $j = 0$ ($b$ non-cube) and $j = 1728$ ($\chi(-a) = -1$, $q \equiv 1 \pmod 4$) because the root-permuting Möbius maps are affine ($x \mapsto \zeta x$ and $x \mapsto -x$). Theorems 4–6 establish obstructions for rational-function identities in $K(X)$ across finite Möbius families and certify small-field polynomial witnesses.

### 2.1 Theorem 4 (`ElligatorPrimeJ0.j0_universal_mobius_nogo`)
*Let $K$ be any field with $\operatorname{char} K \neq 2, 3$, and let $b \in K$ satisfy $\forall x \in K,\, x^3 + b \neq 0$ (so $-b$ is not a cube). Then for every $m \in \mathbb{N}$, every $m$-tuple of non-constant Möbius maps $M_i(X) = (\alpha_i X + \beta_i)/(\gamma_i X + \delta_i)$ with $\alpha_i\delta_i - \beta_i\gamma_i \neq 0$, and every $c \in K$, $R \in K(X)$ satisfying*
$$\prod_{i=0}^{m-1} \big(M_i(X)^3 + b\big) = c \cdot R(X)^2 \quad \text{in } K(X),$$
*$c$ must be a square in $K$.*

**Proof summary (`ElligatorPrimeJ0/NoGoJ0.lean`).** Put $N_i = (\alpha_i X + \beta_i)^3 + b(\gamma_i X + \delta_i)^3$ and $D_i = \gamma_i X + \delta_i$, so $M_i^3 + b = N_i / D_i^3$. Since $-b$ is not a cube, each $N_i$ has degree $3$ and no root in $K$, hence is irreducible (prime) in $K[X]$ and coprime to every linear factor $D_j$.
1. *Partner lemma:* Clearing denominators using $\gcd(\mathrm{num}\,R, \mathrm{denom}\,R) = 1$ in $K[X]$ shows that for $c \neq 0$, every $N_{i_0}$ must divide some $N_j$ with $j \neq i_0$, hence $N_j = \lambda N_{i_0}$ for some $\lambda \in K^\times$.
2. *Rotation lemma:* Expressing $M_j \circ M_{i_0}^{-1}$ as $(A, B; C_c, E)$ with $AE - BC_c = \Delta_{i_0}\Delta_j \neq 0$, the binary cubic identity $(A p + B q)^3 + b(C_c p + E q)^3 = \Delta_{i_0}^3 \lambda (p^3 + b q^3)$ has vanishing $p^2 q$ and $p q^2$ coefficients (via `form_zero`), giving
   $$A^2 B + b C_c^2 E = 0, \qquad A B^2 + b C_c E^2 = 0 \implies A B (A E - B C_c) = 0.$$
   - If $A = 0$, then $B, C_c \neq 0$, forcing $E = 0$ and $(-b C_c / B)^3 = -b$, contradicting that $-b$ is not a cube.
   - Hence $B = 0$, forcing $C_c = 0$ and $A^3 = E^3$, so $M_j^3 = M_{i_0}^3$ identically in $K(X)$!
3. *Descent:* Every pair $(i_0, j)$ satisfies $M_j^3 + b = M_{i_0}^3 + b$, canceling as a square from the product. Strong induction on the finite index set reduces to $1 = c \cdot S^2$, where comparing leading coefficients (`isSquare_of_C_eq_sq`) proves `IsSquare c`. $\square$

### 2.2 Theorem 5 (`ElligatorPrimeJ0.j0_sharp_2torsion_boundary_and_deg2_witness`)
**(i) Sharp boundary:** Over any field $K$ ($\operatorname{char} K \neq 2, 3$, $b \neq 0$), a non-affine Möbius map ($\gamma \neq 0$, $\alpha\delta - \beta\gamma \neq 0$) satisfies $(\alpha X + \beta)^3 + b(\gamma X + \delta)^3 = \lambda(X^3 + b)$ for some $\lambda \neq 0$ **if and only if** $\exists r \in K,\, r^3 = -b$.  
**(ii) Degree-$\le 2$ witness:** Over $\mathbb{F}_7$, $-2 = 5$ is not a cube and $6 = -1$ is a nonsquare, yet the seven degree-$\le 2$ rational branches
$$\frac{3X^2+X+4}{X},\quad 3X^2+2X+1,\quad \frac{3X+4}{X},\quad \frac{X^2+2X+6}{X},\quad \frac{3X+3}{X},\quad 3X^2+5X+1,\quad X^2+2$$
satisfy $\prod_{i=1}^7 Q_i(X)(P_i(X)^3 + 2 Q_i(X)^3) = 6 \cdot R(X)^2$ in $\mathbb{F}_7[X]$ with $R(X) = X^{20} + 2X^{18} + 3X^{16} + 3X^{14} + 4X^{12} + 5X^{10} + 2X^8 + 5X^6 + 6X^2$.

**Proof summary (`ElligatorPrimeJ0/Boundary.lean`).** Part (i) repeats the cubic coefficient elimination ($\alpha\beta(\alpha\delta - \beta\gamma) = 0$) with explicit converse $x \mapsto r^2 / x$ ($\alpha = \delta = 0, \beta = r^2, \gamma = 1, \lambda = b$). Part (ii) is verified directly in $(\mathbb{Z}/7\mathbb{Z})[X]$ via `ring_nf; reduce_mod_char`. $\square$

### 2.3 Theorem 6 (`ElligatorPrimeJ0.j1728_4mobius_nogo_and_6mobius_separation`)
**(i) Four-branch Möbius no-go:** Let $K$ be any field with $\operatorname{char} K \neq 2$, $a \in K^\times$, $-a$ a nonsquare, and $-1$ a square in $K$. For every $m \le 4$ and every $m$-tuple of non-constant Möbius maps $M_i \in \mathrm{PGL}_2(K)$, if
$$\prod_{i=0}^{m-1} \big(M_i(X)^3 + a M_i(X)\big) = c \cdot R(X)^2 \quad \text{in } K(X),$$
then $c$ is a square in $K$.  
**(ii) Six-branch Möbius witness:** Over $\mathbb{F}_5$, $-2 = 3$ is nonsquare, $-1 = 4 = 2^2$ is square, and the six Möbius branches $X$, $(X+3)/(X+1)$, $(2X+4)/X$, $(2X+3)/(X+1)$, $2X+3$, $(X+3)/(X+2)$ satisfy $\prod_{i=1}^6 p_i q_i (p_i^2 + 2 q_i^2) = 3 \cdot (X^{11} + 4X^{10} + 4X^7 + 3X^5 + X^2 + 2X)^2$ in $\mathbb{F}_5[X]$ with $3$ nonsquare.

**Proof summary (`ElligatorPrimeJ0/NoGoJ1728.lean`, `ElligatorPrimeJ0/Boundary.lean`).**
1. *Lift to $K[X]$:* Setting $p_i = \alpha_i X + \beta_i$, $q_i = \gamma_i X + \delta_i$, and $H_i = p_i^2 + a q_i^2$, we have $M_i^3 + a M_i = (p_i q_i H_i) / (q_i^2)^2$. Because the denominator is already a square, $\gcd(\mathrm{num}\,S, \mathrm{denom}\,S) = 1$ forces $\mathrm{denom}\,S$ to be a unit, lifting the rational-function identity cleanly to $\prod (p_i q_i H_i) = c \cdot W^2$ in $K[X]$ (`poly_sq_of_ratFunc_sq`).
2. *Irreducible quadratic pairing:* Because $-a$ is a nonsquare, every $H_i$ is an irreducible quadratic coprime to every linear polynomial $p_j, q_j$. Prime divisibility forces the $H_i$ to pair off as $H_j = \lambda H_i$, immediately ruling out $m = 1$ and $m = 3$ (and indeed any odd $m$).
3. *Similitude lemma:* Writing $\Delta p_j = A p_i + B q_i$, $\Delta q_j = C_c p_i + E q_i$ with $AE - BC_c = \Delta\Delta' \neq 0$, equating coefficients of $H_j = \lambda H_i$ gives $AB + a C_c E = 0$ and $B^2 + a E^2 = a(A^2 + a C_c^2)$. The Brahmagupta–Fibonacci identity $(A^2 + a C_c^2)(B^2 + a E^2) = (AB + a C_c E)^2 + a(AE - BC_c)^2$ yields $AE - BC_c = \mu(A^2 + a C_c^2)$ with $\mu \in \{1, -1\}$, hence $B = -\mu a C_c$, $E = \mu A$, and $\Delta^2 \lambda = A^2 + a C_c^2$.
   - *Good pairs ($A = 0$ or $C_c = 0$):* Here $M_j \in \{\pm M_i, \pm a/M_i\}$, and the pair contributes $\pm 1$ (a square, since $-1$ is a square) times a polynomial square, reducing $m$ by $2$.
   - *Bad pairs ($A \neq 0$ and $C_c \neq 0$):* Setting $r = \mu A / C_c \in K^\times$, the four linear factors $p_i, q_i, r p_i - a q_i, p_i + r q_i$ are pairwise coprime (`isCoprime_linComb`), so their product $Q_r(p_i, q_i) = p_i q_i (r p_i - a q_i)(p_i + r q_i)$ is square-free. For $m = 2$, `sqfree_quad_dvd` forces $Q_r(p_0, q_0) \mid 1$, contradicting $\Delta_0 \neq 0$.
4. *Klein four-group binary quartic matching ($m = 4$ with two bad pairs):* Square-free divisibility in both directions forces $Q_{r_2}(p_k, q_k) = \kappa \cdot Q_{r_1}(p_0, q_0)$ for some $\kappa \in K^\times$, and comparing leading coefficients reduces `IsSquare c` to proving `IsSquare ((r_1^2 + a)(r_2^2 + a)\rho)` whenever $Q_{r_2}(u U + v V, w U + z V) = \rho\, Q_{r_1}(U, V)$ as binary quartics (`bin_quartic_zero`, $uz - vw \neq 0$). Evaluating at $(U, V) = (-v, u)$ splits into four cases ($v = 0$, $u = 0$, $-a u - r_1 v = 0$, $v - r_1 u = 0$). The Klein four-group symmetries
   $$\tau_1(U, V) = (-a V, U), \qquad \tau_2(U, V) = (r_1 U - a V, -(U + r_1 V))$$
   preserve $Q_{r_1}$ up to exact squares ($a^2$ and $(r_1^2 + a)^2$) and act transitively on the four linear factors, reducing all four cases to $v = 0$. Evaluating at $(1, 0)$ yields $u w (r_2 u - a w)(u + r_2 w) = 0$; in each of the three resulting cases ($w = 0$, $r_2 u = a w$, $u = -r_2 w$), exact ring identities give $(r_1^2 + a)(r_2^2 + a)\rho = \pm(\text{square})$, which is a square since $-1$ is a square! $\square$

---

## 3. Isogeny Transport for `secp256k1`, Pallas, and Vesta (Theorems 7–9)

When a $j = 0$ curve $E_{0,b}: y^2 = x^3 + b$ satisfies the transport hypothesis $x_0^3 = -4b$ (which holds for `secp256k1`, Pallas, and Vesta, though not on every prime-order $j = 0$ curve—for example, $y^2 = x^3 + 3$ over $\mathbb{F}_7$ has $13$ rational points and neither $-3 = 4$ nor $-12 = 2$ is a cube), a 3-isogeny moves off $j = 0$ onto $E'$, where Case I (Theorem 2) applies and transports back to $E_{0,b}$ via $\hat\psi$. On `secp256k1`, the 3-isogeny between $E'$ ($A', B' = 1771$) and `secp256k1` itself is already specified in [RFC9380, §8.7 & Appendix E.1]; Theorems 7–9 formally verify the generic closed-form formulas over arbitrary fields with $x_0^3 = -4b$ and use them to transport an invertible Elligator Prime encoding onto `secp256k1`, Pallas, and Vesta.

### 3.1 Theorem 7 (`ElligatorPrimeJ0.universal_cm_3isogeny_j0`)
*Let $K$ be any field with $\operatorname{char} K \notin \{2, 3, 5, 11, 23\}$ and $b, x_0 \in K$ with $b \neq 0$ and $x_0^3 = -4b$. Define*
$$E' : y^2 = x^3 - 30 x_0^2 x + 253 b.$$
*Then $\Delta(E') = -16 \cdot 243\, b^2 \neq 0$, $c_4(E') = 1440 x_0^2 \neq 0$, $c_6(E') = -218592 b \neq 0$, and $j(E') = c_4(E')^3 / \Delta(E') = -12288000 \notin \{0, 1728\}$ (the CM $j$-invariant for discriminant $D = -27$, order $\mathbb{Z}[3\omega]$).*

Explicit Vélu formulas [Vél71] for the cyclic 3-torsion subgroup with abscissa $x = x_0$ (where $y^2 = x_0^3 + b = -3b$ over $K(\sqrt{-3b})$) give the rational maps:
$$\psi(x, y) = \left(\frac{x^3 - 2x_0 x^2 + 7x_0^2 x - 3x_0^3}{(x - x_0)^2},\; y \cdot \frac{(x - x_0)^3 - 6 x_0^2 x}{(x - x_0)^3}\right),$$
$$\hat\psi(x, y) = \left(\frac{x^3 + 6x_0 x^2 + 3x_0^2 x - 19x_0^3}{9(x + 3x_0)^2},\; y \cdot \frac{x^3 + 9x_0 x^2 + 33x_0^2 x + 47x_0^3}{27(x + 3x_0)^3}\right).$$

**Proof summary (`VeluFramework.lean`, `IsoCerts.lean`, `Isogeny.lean`, `Triple.lean`, `Iso7.lean`).**
- *Invariants:* Since $x_0^6 = 16b^2$, we obtain $\Delta(E') = -2^4 \cdot 3^5 b^2$, $c_4(E') = 2^5 \cdot 3^2 \cdot 5 x_0^2$, $c_6(E') = -2^5 \cdot 3^3 \cdot 11 \cdot 23 b$, and $j(E') - 1728 = -2^6 \cdot 3 \cdot 11^2 \cdot 23^2$, showing $\operatorname{char} K \notin \{2, 3, 5, 11, 23\}$ is the exact non-degeneracy condition.
- *Group homomorphisms:* Rather than splitting the Weierstrass chord-tangent addition law into dozens of rational-function subcases, `VeluFramework.additive_of_lines` proves a general criterion: an odd point map sending collinear triples (`Col`, expressed via the three Vieta relations of $x^3 + ax + b - (\ell x + \nu)^2 = (x-x_1)(x-x_2)(x-x_3)$) off the kernel to collinear triples, and lines through the kernel abscissa to vertical lines, is automatically a group homomorphism on `WeierstrassCurve.Affine.Point`. The required polynomial identities for $\psi$ and $\hat\psi$ are certified modulo $x_0^3 + 4b$ via explicit `linear_combination` cofactors generated in SymPy (`IsoCerts.lean`).
- *Dual composition:* `Triple.lean` computes closed-form $3 \bullet P$ on any short Weierstrass curve and certifies $\hat\psi(\psi(P)) = 3 \bullet P$ on $E_{0,b}$ and $\psi(\hat\psi(Q)) = 3 \bullet Q$ on $E'$, handling $\mathcal{O}$, 2-torsion, kernel points, and generic points uniformly (`Iso7.lean`). $\square$

### 3.2 Theorem 8 (`ElligatorPrimeJ0.universal_odd_isogeny_transport_bijection`)
*Let $G', G$ be finite additive abelian groups of equal order $N$, and let $\varphi : G' \to^+ G$, $\hat\varphi : G \to^+ G'$ satisfy $\hat\varphi(\varphi(x)) = d \bullet x$ and $\varphi(\hat\varphi(y)) = d \bullet y$ with $\gcd(d, N) = 1$ and $d \cdot d_{\mathrm{inv}} \equiv 1 \pmod N$. Then $\varphi$ is bijective with inverse $y \mapsto \hat\varphi(d_{\mathrm{inv}} \bullet y)$, and composing any injective, explicitly invertible encoding $(\iota', \mathrm{dec}')$ on $T \to G'$ yields an injective, explicitly invertible encoding $(\varphi \circ \iota',\, y \mapsto \mathrm{dec}'(\hat\varphi(d_{\mathrm{inv}} \bullet y)))$ into $G$ of exact image cardinality $|T|$.*

**Proof summary (`ElligatorPrimeJ0/Transport.lean`).** By Lagrange's theorem (`card_nsmul_eq_zero`), $(d \cdot d_{\mathrm{inv}}) \bullet x = x$ for every $x \in G'$ and $y \in G$, making $y \mapsto \hat\varphi(d_{\mathrm{inv}} \bullet y)$ a two-sided inverse to $\varphi$. Transport of `IsInvEncoding` and image cardinality follows immediately from bijectivity. $\square$

### 3.3 Theorem 9 (`ElligatorPrimeJ0.secp256k1_pallas_vesta_bls12381_encodings`)
Combining Theorems 2, 7, and 8 produces explicit certified injective encodings of image size $(p+1)/2$ on `secp256k1`, Pallas, and Vesta, and clarifies the exact arithmetic behavior of BLS12-381:

| Curve | $b$ | $x_0^3 \equiv -4b \pmod p$? | $3 \nmid r$? | Certified in Theorem 9 |
|---|---|---|---|---|
| **secp256k1** | $7$ | Yes ($x_0$ explicit, $A' = -30x_0^2$, $B' = 1771$) | Yes (`Nat.Coprime 3 secpR`) | Arithmetic facts **unconditional**; `J0Certified` encoding ($D = 3$, image size $(p+1)/2$) **conditional on** `[Fact secpP.Prime]` and `#E(𝔽_p) = secpR` |
| **Pallas** | $5$ | Yes ($x_0$ explicit, $A' = -30x_0^2$, $B' = 1265$) | Yes (`Nat.Coprime 3 pallasR`) | Arithmetic facts **unconditional**; `J0Certified` encoding ($D = 5$, image size $(p+1)/2$) **conditional on** `[Fact pallasP.Prime]` and `#E(𝔽_p) = pallasR` |
| **Vesta** | $5$ | Yes ($x_0$ explicit, $A' = -30x_0^2$, $B' = 1265$) | Yes (`Nat.Coprime 3 pallasP`) | Arithmetic facts **unconditional**; `J0Certified` encoding ($D = 5$, image size $(p+1)/2$) **conditional on** `[Fact pallasR.Prime]` and `#E(𝔽_p) = pallasP` |
| **BLS12-381** | $4$ | **No** ($(-16)^{(p-1)/3} \not\equiv 1 \pmod p$) | — | **Arithmetic facts only:** `Nat.Coprime 11 blsR`, `11 ∣ blsH`, $(-16)^{(p-1)/3} \not\equiv 1 \pmod p$, and $A', B', 4A'^3 + 27B'^2 \not\equiv 0 \pmod p$ for the RFC 9380 11-isogenous curve |

**Key proof ingredients (`ElligatorPrimeJ0/Arith.lean`, `ElligatorPrimeJ0/Cert9.lean`):**
- *Kernel-checked modular exponentiation:* To avoid unverified native evaluation, `Arith.lean` defines a fuel-bounded square-and-multiply function `pmod`, proves `pmod m fuel a b = a ^ b % m` for all $b < 2^{\mathrm{fuel}}$ (`pmod_spec`), and discharges 255–381-bit modular exponentiations strictly inside the Lean kernel via `decide +kernel`.
- *Automatic cardinality equality $\#E'(\mathbb{F}_p) = \#E(\mathbb{F}_p) = r$:* In `Cert9.j0cert_of`, since $\hat\psi \circ \psi = [3]$ and $3 \nmid r$, $\psi$ is injective on $E(\mathbb{F}_p)$. Meanwhile $\ker(\hat\psi)$ requires a point $(-3x_0, y) \in E'(\mathbb{F}_p)$ satisfying $y^2 = (-3x_0)^3 - 30 x_0^2(-3x_0) + 253b = 63 x_0^3 + 253 b = 63(-4b) + 253b = b$; because $b$ is verified to be a **nonsquare** in $\mathbb{F}_p$ (`b = 7` for `secp256k1`, `b = 5` for Pallas and Vesta), $\ker(\hat\psi) = \{\mathcal{O}\}$, so $\hat\psi$ is also injective! Hence `#E'(𝔽_p) = #E(𝔽_p) = r` follows from `Fintype.card_le_of_injective` in both directions without needing Hasse–Tate isogeny invariance from Mathlib.
- *BLS12-381 arithmetic checks:* Over BLS12-381, $-4b = -16$ is a cubic non-residue modulo $p$, so no $\mathbb{F}_p$-rational 3-isogeny off $j = 0$ exists; [RFC9380, Appendix E.2] specifies an 11-isogeny onto $E'_{A', B'}$. Theorem 9 checks the six arithmetic facts $\gcd(11, r_{\mathrm{BLS}}) = 1$, $11 \mid h_{\mathrm{BLS}}$, $(-16)^{(p-1)/3} \not\equiv 1 \pmod p$, and nonsingularity with $A' B' \neq 0$ of $E'$. *(Divisibility $11 \mid h_{\mathrm{BLS}}$ alone does not establish whether the specific RFC 9380 11-isogeny has a nontrivial rational kernel on $E'(\mathbb{F}_p)$; no kernel property of the 11-isogeny is formalized.)*

---

## 4. Scope Boundaries and Verification

- **What is not formalized:** Characteristics 2 and 3 of ePrint 2026/3058 (Sections 5–6, Theorems 16 & 18); pointwise 4-branch constructions at $j = 1728$ (Theorem 6(i) only rules out rational-function identities in $K(X)$); a controlled-fibre encoding for the 6-branch $\mathbb{F}_5$ polynomial identity in Theorem 6(ii); constant-time execution or operation-count benchmarks; primality of `secpP`, `pallasP`, `pallasR`, `blsP`; elliptic-curve point-counting `#E(𝔽_p) = r` for `secp256k1`, Pallas, and Vesta (assumed as explicit hypotheses in Theorem 9); or the explicit 11-isogeny map, encoding, or rational-kernel check on BLS12-381 (only the six arithmetic facts are formalized for BLS12-381).
- **Machine verification:** Under Lean `v4.35.0` + Mathlib (`v4.35.0`), `lake build` compiles all 18 `.lean` files (4,980 lines total; `Challenge.lean` is 298 lines and 20,951 bytes with zero custom `structure`/`inductive`/`class` types) with **0 errors and 0 warnings**. `#print axioms` on all nine declarations in `comparator.json` returns strictly `[propext, Classical.choice, Quot.sound]`, zero occurrences of `sorry`, `admit`, `axiom`, or `native_decide` appear outside `Challenge.lean`, and a local run of `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` prints `Your solution is okay!` across all six locally invoked checkers (Lean paranoid kernel, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, and Lean default kernel; separate from any Palomar Registry verification).
- **Methodology & Verification:** Problem formulation, theorem specification, literature alignment, and final technical review were led by Saurabh Kumar, using AI-assisted Lean 4 proving and audit tools (Claude Code / Opus and Antigravity / Gemini) under author direction to explore proof strategies, draft formal proofs, generate algebraic certificates, and cross-check edge cases. All theorems are machine-checked in Lean 4 with zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and locally verified against `Challenge.lean` via multi-kernel `lake comparator --paranoid`.

---

## References

- **[FJ26]** M. Fadavi and D. Jao, *Elligator Prime: Injective Encodings to Elliptic Curves Without Torsion Assumptions*, IACR Cryptology ePrint Archive, Paper 2026/3058 (2026), https://eprint.iacr.org/2026/3058.
- **[BHKL13]** D. J. Bernstein, M. Hamburg, A. Krasnova, and T. Lange, *Elligator: Elliptic-Curve Points Indistinguishable from Uniform Random Strings*, ACM CCS 2013, pp. 967–980, doi:10.1145/2508859.2516734.
- **[RFC9380]** A. Faz-Hernandez, S. Scott, N. Sullivan, R. S. Wahby, and C. A. Wood, *Hashing to Elliptic Curves*, IETF RFC 9380 (August 2023), Section 8.7 and Appendices E.1 (`secp256k1` 3-isogeny) & E.2 (BLS12-381 11-isogeny), doi:10.17487/RFC9380.
- **[Sil09]** J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics, vol. 106, Springer (2009), doi:10.1007/978-0-387-09494-6.
- **[Vél71]** J. Vélu, *Isogénies entre courbes elliptiques*, Comptes Rendus de l'Académie des Sciences, Série A-B, 273, 238–241 (1971).
