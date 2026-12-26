# Electron-Mediated Néel Order and Singlet Insulator Gaps in Pure Half-Filled Kondo Lattices

This Lean 4.36.0 formalization establishes both regimes of Doniach's phase
diagram on the same microscopic pure half-filled spin-1/2 Kondo lattice
Hamiltonian, with **no direct Heisenberg exchange between localized spins**
($J_H = 0$) and centered on-site Hubbard repulsion $u \ge 0$: a
volume-independent Kondo singlet insulator with neutral and charge gaps at
strong coupling ($g \ge 9$ on the zero-flux honeycomb lattice and $g \ge 18$
on the $\pi$-flux cubic lattice, for all $u \ge 0$), and electron-mediated
RKKY Néel long-range order at weak coupling—at zero temperature on the
honeycomb lattice ($u = 0$, $0 < g \le 2^{-22}$) and at positive temperature
on the $\pi$-flux cubic lattice ($0 < T \le g^2/160$ both at $u = 0$ and under
finite repulsion $0 \le u \le g/8$), together with a two-sided $O(g^2)$
thermal transition window, suppression of normalized localized-spin
fluctuations for every bounded spatial profile ($\lvert f_i \rvert \le 1$),
and a sitewise grand-canonical Curie response bound.

## Microscopic model and conventions

On a finite site set $V$, each site carries one spin-1/2 itinerant electron
orbital and one localized spin-1/2 moment, giving an $8$-dimensional local
Hilbert space in the basis order
$\lvert \uparrow\Downarrow\rangle$,
$\lvert \downarrow\Uparrow\rangle$,
$\lvert \uparrow\Uparrow\rangle$,
$\lvert \downarrow\Downarrow\rangle$,
$\lvert \varnothing\Uparrow\rangle$,
$\lvert \varnothing\Downarrow\rangle$,
$\lvert \uparrow\downarrow\Uparrow\rangle$,
$\lvert \uparrow\downarrow\Downarrow\rangle$
(with $\uparrow$ created to the left of $\downarrow$ in a doublon). All
observables in the statements are represented by real matrices in the
occupation basis $\mathrm{Config}(V) = V \to \mathrm{Fin}\ 8$, and energies
are measured in units of the hopping amplitude $t = 1$. Given an injective
Jordan–Wigner site ordering $o : V \to \mathbb{N}$ and a real symmetric
hopping matrix $J : V \times V \to \mathbb{R}$, the Hamiltonian
([`H`](Challenge.lean#L40)) is

$$
H(o, J, g, u)
  = -\sum_{i,j \in V} \sum_{\sigma \in \lbrace \uparrow, \downarrow \rbrace}
      J_{ij}\thinspace c_{i\sigma}^\dagger c_{j\sigma}
    + \sum_{i \in V} \left(
        g\thinspace \mathbf{s}_i \cdot \mathbf{S}_i
        + \frac{u}{2}\thinspace (n_i - 1)^2
      \right),
$$

where $c_{i\sigma}$ obeys the canonical anticommutation relations
([`car`](Challenge.lean#L97), [`car_mixed`](Challenge.lean#L100)),
$`\mathbf{s}_i`$ and $`\mathbf{S}_i`$ are the local electron and localized
spin-1/2 operators, $Q_i = n_i - 1$ is the centered site charge
(`charge`), and $Q_{\mathrm{tot}} = \sum_i Q_i$ (`totalQ`). The on-site
exchange splits as
$`\mathbf{s}_i \cdot \mathbf{S}_i = \tfrac{1}{4}(1 - Q_i^2) - P_i`$
([`exchange_split`](Challenge.lean#L90)), where $P_i$ (`P i`) projects onto
the local Kondo singlet, $Q_i^2$ (`Q i`) onto empty/doubly occupied sites,
and $T_i = 1 - P_i - Q_i^2$ (`T i`) onto the local triplet; hence the shifted
atomic energies above $-3g/4$ are $0$ (singlet), $g$ (triplet), and
$3g/4 + u/2$ (holon/doublon). Note that
$\tfrac{u}{2}(n_i - 1)^2 = u(n_{i\uparrow} - \tfrac{1}{2})(n_{i\downarrow} - \tfrac{1}{2}) + \tfrac{u}{4}$,
so $u$ is the standard particle-hole symmetric Hubbard repulsion strength.

A real linear functional $\omega$ on real matrices (`State`) satisfies
$\omega(1) = 1$, $\omega(A^{\mathsf{T}}) = \omega(A)$, and
$\omega(A^{\mathsf{T}} A) \ge 0$ (the restriction of a quantum density-matrix
state to real observables). Exact half filling (`Half`) is defined by
$\omega(Q_{\mathrm{tot}}^2) = 0$ and proved equivalent to the zero-charge
sector $\omega(Q_{\mathrm{tot}} A) = 0$ ([`half_iff`](Challenge.lean#L167)).
For a real profile $f : V \to \mathbb{R}$, we write
$M(f) = \sum_i f_i S_i^z$ (`M f`) and $W_{ij} = \omega(S_i^z S_j^z)$ (`zz`).
The two periodic lattice families are:

* **Zero-flux honeycomb tori** [`Honey L`](Challenge.lean#L73):
  $`\mathrm{Bool} \times \mathbb{Z}_{L+3} \times \mathbb{Z}_{L+3}`$
  ($2(L+3)^2$ sites, coordination $3$, uniform hopping $J_{ij} = 1$,
  sublattice sign $\eta = \pm 1$).
* **$\pi$-flux cubic tori** [`Cube m`](Challenge.lean#L81):
  $`(\mathbb{Z}_{4m+6})^3`$ ($(4m+6)^3$ sites, coordination $6$, signed
  nearest-neighbor hopping [`cubeJ m`](Challenge.lean#L86) with flux $\pi$
  through every oriented elementary plaquette including periodic seams,
  [`plaquette`](Challenge.lean#L105), and bipartite sign
  $\eta(x) = \prod_{a=1}^3 (-1)^{x_a}$).

## Main results

**1. Strong-coupling Kondo singlet insulator, gaps, and correlation decay.**
For any finite nonempty graph with zero-diagonal real symmetric hopping
satisfying $\sum_j J_{ij}^2 \le z$, $g > 0$, $u \ge 0$, and $g^2 \ge 27z$,
every half-filled ground state obeys the nonperturbative excitation budget
$13 g^2 (q + \tau) + \tfrac{39}{2} g u q \le 27 z p$
([`ground_budget`](Challenge.lean#L112)) and mean singlet bound
$p \ge 13 g^2 / (13 g^2 + 27 z)$ ([`singlet_weight`](Challenge.lean#L118)),
where $p$, $q$, and $\tau$ are the site averages of $P_i$, $Q_i^2$, and $T_i$.
In particular, $p \ge 13/14$ for $g \ge 9$ on every honeycomb torus
([`honey_strong`](Challenge.lean#L123)) and $p \ge 26/27$ for $g \ge 18$ on
every $\pi$-flux cubic torus ([`cube_strong`](Challenge.lean#L130)).

Using a volume-independent real matrix similarity transformation
(Kirkwood–Thomas fixed point on excited-site multiplets),
[`uniform_both`](Challenge.lean#L189) establishes a unique half-filled spin
singlet ground state with neutral gap $d = g - 45 Z$, charge gap
$(3d/4 + u/2)\lvert q \rvert$ for any charge change $q \ne 0$, and magnetic
variance bound $4 d\thinspace \omega(M(f)^2) \le g \sum_i f_i^2$ for every
real symmetric hopping with absolute row sums at most $Z$, $u \ge 0$, and
$g \ge 155 Z$. On the periodic lattices, symmetry-sharpened multiplet
estimates reach $g = 3 Z$ uniformly in volume for all $u \ge 0$:

| Lattice family | Coupling range | Neutral gap lower bound $d$ | Minimum $d$ | Local singlet weight | Theorems |
| --- | --- | --- | --- | --- | --- |
| Honeycomb (`Honey L`) | $g \ge 9$, $u \ge 0$ | $g - 177/20$ | $3/20$ | $\omega(P_i) \ge 13/14$ | [`honey_uniform`](Challenge.lean#L196), [`honey_local`](Challenge.lean#L229), [`honey_decay`](Challenge.lean#L213) |
| $\pi$-flux cubic (`Cube m`) | $g \ge 18$, $u \ge 0$ | $g - 177/10$ | $3/10$ | $\omega(P_i) \ge 26/27$ | [`cube_uniform`](Challenge.lean#L198), [`cube_local`](Challenge.lean#L232), [`cube_decay`](Challenge.lean#L215) |

For every thermodynamic subsequential limit $W$ of the localized $z$-spin
correlations, $\sum_j W_{ij}^2 \le g / (16 d)$ for each fixed site $i$, so
$W_{ij} \to 0$ as $j$ leaves finite sets ([`honey_decay`](Challenge.lean#L213),
[`cube_decay`](Challenge.lean#L215)), and the honeycomb $R \times R$
staggered cell variance decays as $O(R^{-2})$
([`honey_block_decay`](Challenge.lean#L281)). Moreover,
[`charge_plateau`](Challenge.lean#L221) shows that the half-filled singlet is
the unique minimizer of $H - \mu Q_{\mathrm{tot}}$ over all states (including
charge-fluctuating competitors) for $\lvert \mu \rvert < 3d/4 + u/2$.

**2. Finite-volume Lieb–Shen–Tsunetsugu uniqueness and strict spin signs.**
For every finite connected real bipartite box, every $g > 0$, and every
$u \ge 0$, [`bipartite_finite`](Challenge.lean#L243) (and on the two periodic
families [`honey_finite`](Challenge.lean#L246),
[`cube_finite`](Challenge.lean#L248)) proves that the half-filled ground state
is the unique global ground state over all charge sectors, is a total spin
singlet, has a strictly positive finite-volume gap, and satisfies strict
bipartite correlation signs $\eta_i \eta_j \omega(S_i^z S_j^z) > 0$,
$\eta_i \eta_j \omega(S_i^z s_j^z) < 0$, and
$\eta_i \eta_j \omega(s_i^z s_j^z) > 0$ for all sites $i, j$. Thermodynamic
subsequential limits exist at every $g > 0$, $u \ge 0$ and preserve
positivity, translation invariance, weak staggered signs, and diagonal $1/4$
([`honey_bulk`](Challenge.lean#L258), [`cube_bulk`](Challenge.lean#L264)).

**3. Weak-coupling zero-temperature RKKY Néel order on the honeycomb lattice.**
At $u = 0$ and any fixed coupling $0 < g \le 2^{-22}$ on the zero-flux
honeycomb lattice (using the exact same Hamiltonian as `honey_uniform` and
`honey_decay`), [`honey_neel`](Challenge.lean#L838) proves that thermodynamic
subsequential limits $W$ of the half-filled ground-state localized $z$-spin
correlations exist, and every such limit $W$ has a single strictly positive
infinite-distance staggered limit

$$
\lim_{j \to \infty} \eta_i \eta_j W_{ij} = b,
\qquad
0.0026 \le b \le \frac{1}{4},
$$

uniformly across all starting sites $i$ (with the volume limit taken at fixed
$g$ before sending the separation to infinity). The proof combines exact
interacting spin-response estimates against the cutoff free bubble $K_{ij}$ at
$d = g/20$ ([`honey_rkky`](Challenge.lean#L529),
[`honey_response`](Challenge.lean#L546)), reflection positivity of both the
cutoff RKKY kernel and the two-time interacting slab transfer matrix
([`honey_modes`](Challenge.lean#L662),
[`honey_mixed`](Challenge.lean#L760)), a tuned dimer lower bound
([`honey_dimer`](Challenge.lean#L625)), real-space block-to-pointwise
transfer ([`honey_distance`](Challenge.lean#L764)), and a kernel-verified
177-interval rational certificate ([`honey_price`](Challenge.lean#L823),
[`scripts/honey_grid.py`](scripts/honey_grid.py)).

**4. Finite-temperature RKKY Néel order, $O(g^2)$ transition window, and Curie bound on the $\pi$-flux cube.**
On the $\pi$-flux cubic tori of side $4m + 6$, for every $g \ge 0$, $u \ge 0$,
$T > 0$, and staggered field $h \in \mathbb{R}$,
[`cube_spontaneous`](Challenge.lean#L889) proves that the canonical
half-filled and symmetric grand-canonical free energies per site converge to a
common thermodynamic limit $f(g, u, T, h)$ (`freeBulk`), and that the
spontaneous staggered magnetization
$m(g, u, T) = \lim_{h \downarrow 0} [f(g, u, T, 0) - f(g, u, T, h)] / h$
(`cubeMagnetization`) exists and lies in $[0, 1/2]$. Defining the upper
critical temperature endpoint
$T_c(g, u) = \sup\lbrace T > 0 : m(g, u, T) > 0 \rbrace$ (`cubeTc`), without
assuming monotonicity of $m$ or uniqueness of a transition:

* **Zero Hubbard coupling ($u = 0$, $0 < g \le 2^{-62}$):** For every
  $0 < T \le g^2 / 160$, the zero-field squared staggered magnetization per
  site in the symmetric grand ensemble is at least $0.0004$ on all
  sufficiently large tori ([`cube_grand_order`](Challenge.lean#L874)), and the
  thermodynamic spontaneous magnetization satisfies $m(g, 0, T) \ge 0.00012$
  ([`cube_spontaneous`](Challenge.lean#L889)). Conversely, $m(g, 0, T) = 0$
  for all $T \ge 2^{51} g^2$ ([`cube_thermal_sharp`](Challenge.lean#L987)),
  giving $g^2/160 \le T_c(g, 0) \le 2^{51} g^2$.
* **Finite Hubbard repulsion ($0 \le u \le 2^{-75}$, $0 < g \le 2^{-72}$ with $8 u \le g$):**
  Both lower bounds (0.0004 for the zero-field squared magnetization and
  0.00012 for $`m(g, u, T)`$) persist uniformly on $0 < T \le g^2/160$
  ([`cube_hubbard_order`](Challenge.lean#L945)), while centered density
  cancellations in the discrete imaginary-time Wick/auxiliary-fermion
  expansion force $m(g, u, T) = 0$ for all $T \ge 2^{59} g^2$
  ([`cube_hubbard_window`](Challenge.lean#L966)), giving
  $g^2/160 \le T_c(g, u) \le 2^{59} g^2$.
  An earlier uncentered route also gives $T_c(g, u) \in [g^2/160, 2^{84} g^2]$
  for $0 < u \le 2^{-144}$ and $\sqrt{u} \le g \le 2^{-72}$
  ([`cube_hubbard_scale`](Challenge.lean#L961)), and a uniform high-temperature
  bound gives $m(g, u, T) = 0$ for $T \ge 512$ whenever $3g/4 + u/2 \le 1$
  ([`cube_heat_bound`](Challenge.lean#L896)).
* **High-temperature Curie bound and vanishing magnetization fluctuations:**
  Throughout both weak-coupling high-temperature regions
  ($u = 0$, $0 < g \le 2^{-62}$, $T \ge 2^{51} g^2$; or
  $0 < g \le 2^{-72}$, $0 \le u \le g/8$, $T \ge 2^{59} g^2$),
  [`cube_curie_bound`](Challenge.lean#L971) proves for every real profile with
  $\lvert f_i \rvert \le 1$ that the grand-canonical variance satisfies
  $\langle M(f)^2 \rangle \le 1024 N$ on every cubic box, adding $-b M(f)$
  with $0 < b \le 2^{23} g T$ produces a sitewise Curie response
  $\lvert \langle S_i^z \rangle \rvert \le 256 b / T$, and on all sufficiently
  large boxes **both** canonical and grand-canonical ensembles satisfy
  $\langle M(f)^2 \rangle \le 6 (1024 + g/T) N (1 + \log(N + 1))$, whence
  $\langle M(f_m)^2 \rangle / N_m^2 \to 0$ for arbitrary box-dependent bounded
  profiles.

[Independent specification](Challenge.lean) · [Proof entry point](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Verification record](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Verified theorems

All 114 public theorems are independently specified in
[`Challenge.lean`](Challenge.lean) (990 physical lines, 73,050 bytes, sole
import `Mathlib`, with one `by sorry` placeholder per theorem slot) and proved
without importing `Challenge.lean` by [`Solution.lean`](Solution.lean) and the
1,785 modules in [`Kondo/`](Kondo/), using zero `sorry` placeholders and only
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Model identities, ground-state existence, and strong-coupling excitation budgets

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`exchange_split`](Challenge.lean#L90) | Local exchange identity $\mathbf{s}\cdot\mathbf{S} = \frac{1}{4}(1 - Q^2) - P$ with eigenvalues $-3/4, 1/4, 0$. | [Atom.lean](Kondo/Atom.lean#L56) |
| [`singlet_sandwich`](Challenge.lean#L93) | Singlet compression $P c_\sigma^\dagger c_\tau P = \frac{1}{2}\delta_{\sigma\tau} P$. | [Atom.lean](Kondo/Atom.lean#L81) |
| [`car`](Challenge.lean#L97) | Fermionic anticommutation $\lbrace c_{i\sigma}, c_{j\tau}\rbrace = 0$ for any injective site order. | [CAR.lean](Kondo/CAR.lean#L126) |
| [`car_mixed`](Challenge.lean#L100) | Canonical anticommutation $\lbrace c_{i\sigma}, c_{j\tau}^\dagger\rbrace = \delta_{ij}\delta_{\sigma\tau}$ on the full Kondo Fock space. | [CAR.lean](Kondo/CAR.lean#L133) |
| [`plaquette`](Challenge.lean#L105) | Oriented plaquette hopping product equals $-1$ (flux $\pi$) on every elementary face of `Cube m`. | [Flux.lean](Kondo/Flux.lean#L130) |
| [`ground_exists`](Challenge.lean#L109) | Existence of a minimizing half-filled state for every finite real Hamiltonian. | [Existence.lean](Kondo/Existence.lean#L70) |
| [`ground_budget`](Challenge.lean#L112) | Nonperturbative bound $13g^2(q+\tau) + \frac{39}{2}guq \le 27z p$ for $g^2 \ge 27z$. | [Weight.lean](Kondo/Weight.lean#L40) |
| [`singlet_weight`](Challenge.lean#L118) | Uniform mean singlet lower bound $p \ge 13g^2/(13g^2+27z)$ for $u \ge 0$, $g^2 \ge 27z$. | [Weight.lean](Kondo/Weight.lean#L55) |
| [`honey_strong`](Challenge.lean#L123) | Honeycomb singlet weight $\ge 13/14$, excitation budget, and shifted energy density in $[-27/(13g), 0]$ for $g \ge 9$. | [Lattice.lean](Kondo/Lattice.lean#L42) |
| [`cube_strong`](Challenge.lean#L130) | $\pi$-flux cubic singlet weight $\ge 26/27$, excitation budget, and shifted energy density in $[-54/(13g), 0]$ for $g \ge 18$. | [Lattice.lean](Kondo/Lattice.lean#L58) |

### 2. Free resolvent bubble and cutoff exchange kernels

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`free_unit`](Challenge.lean#L147) | Invertibility of $i s + J$ for symmetric real $J$ and $s > 0$. | [Free.lean](Kondo/Free.lean#L59) |
| [`bubble_sign`](Challenge.lean#L149) | Exact bipartite sign $R_{ij}(s) R_{ji}(s) = -\eta_i\eta_j \lvert R_{ij}(s)\rvert^2$ for the free resolvent. | [Free.lean](Kondo/Free.lean#L110) |
| [`tail_integrable`](Challenge.lean#L151) | Integrability of $\lvert R_{ij}(s)\rvert^2$ on $(d, \infty)$ for every $d > 0$. | [Cut.lean](Kondo/Cut.lean#L30) |
| [`cutoff_kernel`](Challenge.lean#L153) | Sign identity `bubbleK = -η_i η_j freeK`, nonnegativity, strict positivity on bonds, and column sum $\le 1/(\pi d)$. | [Cut.lean](Kondo/Cut.lean#L114) |
| [`cutoff_spread`](Challenge.lean#L159) | Volume-uniform second spatial moment $\sum_i f_i^2 K_{ij} \le z^2/(3\pi d^3)$ for $1$-Lipschitz $f$ with $f_j = 0$. | [Spread.lean](Kondo/Spread.lean#L115) |
| [`honey_edge_lower`](Challenge.lean#L162) | Nearest-neighbor lower bound `bubbleK ≥ 2/(405π)` on `Honey L` for $0 < d \le 3/2$. | [EdgeInt.lean](Kondo/EdgeInt.lean#L67) |
| [`cube_edge_lower`](Challenge.lean#L164) | Nearest-neighbor lower bound `bubbleK ≥ 1/(1620π)` on `Cube m` for $0 < d \le 3$. | [EdgeInt.lean](Kondo/EdgeInt.lean#L77) |

### 3. Symmetries, strong-coupling singlet gaps, charge plateau, and correlation decay

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`half_iff`](Challenge.lean#L167) | Equivalence of $\omega(Q_{\mathrm{tot}}^2) = 0$ and the exact zero-charge sector $\omega(Q_{\mathrm{tot}} A) = 0$. | [Sector.lean](Kondo/Sector.lean#L15) |
| [`charge_H`](Challenge.lean#L168) | Total electron charge conservation $[Q_{\mathrm{tot}}, H] = 0$. | [Spin.lean](Kondo/Spin.lean#L84) |
| [`plus_H`](Challenge.lean#L170) | Global $SU(2)$ spin raising symmetry $[S_{\mathrm{tot}}^+, H] = 0$. | [Spin.lean](Kondo/Spin.lean#L91) |
| [`total_su`](Challenge.lean#L172) | Global spin algebra $[S_{\mathrm{tot}}^+, S_{\mathrm{tot}}^-] = 2 S_{\mathrm{tot}}^z$. | [Spin.lean](Kondo/Spin.lean#L101) |
| [`f_sum`](Challenge.lean#L175) | Exact localized-spin double commutator $[M(f), [H, M(f)]] = \frac{g}{2}\sum_i f_i^2 (P_i - T_i^0)$. | [FSum.lean](Kondo/FSum.lean#L66) |
| [`finite_both`](Challenge.lean#L180) | Explicit finite-volume insulator gap and magnetic variance bound for $9g^2 > 16(N+2)z$. | [Variance.lean](Kondo/Variance.lean#L66) |
| [`uniform_both`](Challenge.lean#L189) | Volume-independent insulator gap $d = g - 45Z$ and magnetic variance bound for arbitrary hopping ($\sum_j\lvert J_{ij}\rvert \le Z$, $g \ge 155Z$). | [Coarse.lean](Kondo/Coarse.lean#L18) |
| [`honey_uniform`](Challenge.lean#L196) | Volume-independent honeycomb insulator with neutral gap $d = g - 177/20$ for $g \ge 9$, $u \ge 0$. | [Sharp.lean](Kondo/Sharp.lean#L18) |
| [`cube_uniform`](Challenge.lean#L198) | Volume-independent $\pi$-flux cubic insulator with neutral gap $d = g - 177/10$ for $g \ge 18$, $u \ge 0$. | [Sharp.lean](Kondo/Sharp.lean#L26) |
| [`honey_decay`](Challenge.lean#L213) | Thermodynamic limit existence, $\sum_j W_{ij}^2 \le g/(16(g - 177/20))$, and $W_{ij} \to 0$ on honeycomb for $g \ge 9$. | [Sharp.lean](Kondo/Sharp.lean#L34) |
| [`cube_decay`](Challenge.lean#L215) | Thermodynamic limit existence, $\sum_j W_{ij}^2 \le g/(16(g - 177/10))$, and $W_{ij} \to 0$ on $\pi$-flux cube for $g \ge 18$. | [Sharp.lean](Kondo/Sharp.lean#L39) |
| [`sectors_exist`](Challenge.lean#L217) | Nonemptiness of every integer charge sector $q = \pm k$ for $0 \le k \le \lvert V \rvert$. | [Doping.lean](Kondo/Doping.lean#L99) |
| [`charge_plateau`](Challenge.lean#L221) | Grand-canonical incompressibility plateau for $\lvert \mu \rvert < 3d/4 + u/2$ over all states. | [Plateau.lean](Kondo/Plateau.lean#L55) |
| [`honey_local`](Challenge.lean#L229) | Sitewise singlet weight $\omega(P_i) \ge 13/14$ and magnetic variance bound on honeycomb ($g \ge 9$). | [Pointwise.lean](Kondo/Pointwise.lean#L85) |
| [`cube_local`](Challenge.lean#L232) | Sitewise singlet weight $\omega(P_i) \ge 26/27$ and magnetic variance bound on $\pi$-flux cube ($g \ge 18$). | [Pointwise.lean](Kondo/Pointwise.lean#L93) |

### 4. Finite-volume uniqueness, strict signs, bulk limits, and honeycomb block averages

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`bipartite_finite`](Challenge.lean#L243) | Global ground-state uniqueness, spin-singlet property, finite-volume gap, and strict staggered spin signs for all $g > 0$, $u \ge 0$. | [FinLaw.lean](Kondo/FinLaw.lean#L66) |
| [`honey_finite`](Challenge.lean#L246) | Specialization of `bipartite_finite` to every honeycomb torus `Honey L`. | [PathLaw.lean](Kondo/PathLaw.lean#L89) |
| [`cube_finite`](Challenge.lean#L248) | Specialization of `bipartite_finite` to every $\pi$-flux cubic torus `Cube m`. | [PathLaw.lean](Kondo/PathLaw.lean#L94) |
| [`honey_bulk`](Challenge.lean#L258) | Existence and positivity, translation invariance, and staggered signs of honeycomb bulk spin limits for all $g > 0$, $u \ge 0$. | [Translations.lean](Kondo/Translations.lean#L44) |
| [`cube_bulk`](Challenge.lean#L264) | Existence and positivity, translation invariance, and staggered signs of cubic bulk spin limits for all $g > 0$, $u \ge 0$. | [Translations.lean](Kondo/Translations.lean#L61) |
| [`honey_variance`](Challenge.lean#L277) | Convergence of $R \times R$ staggered cell variance to its infimum $b \in [0, 1/4]$ for every honeycomb bulk limit. | [CellLimit.lean](Kondo/CellLimit.lean#L44) |
| [`honey_block_decay`](Challenge.lean#L281) | Explicit $g / (8(g - 177/20) R^2)$ decay of the honeycomb staggered block variance for $g \ge 9$. | [BlockDecay.lean](Kondo/BlockDecay.lean#L17) |

### 5. Interacting spin response, RKKY energy comparison, and imaginary-time dynamics

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`Kforce_gram`](Challenge.lean#L293) | Exact local anticommutator Gram identity for $[c_\sigma, \mathbf{s}\cdot\mathbf{S}]$. | [DTen.lean](Kondo/DTen.lean#L42) |
| [`Kspin_gram`](Challenge.lean#L294) | Exact local anticommutator Gram identity for $[S^z c_\sigma, \mathbf{s}\cdot\mathbf{S}]$. | [DTen.lean](Kondo/DTen.lean#L47) |
| [`torque_gram`](Challenge.lean#L295) | Exact local Gram square of the spin torque $[S^z, \mathbf{s}\cdot\mathbf{S}]$. | [DTen.lean](Kondo/DTen.lean#L57) |
| [`short_time`](Challenge.lean#L296) | Exact linear short-time two-leg coefficient yielding $\frac{g}{8} S_i^z - \frac{u}{4} s_i^z$. | [Slope.lean](Kondo/Slope.lean#L57) |
| [`sharp_cut_error`](Challenge.lean#L308) | Uniform Fermi-factor resolvent cutoff bound $\lvert f_T(x) - \mathrm{cutF}_d(x)\rvert \le d^2 / (2(d^2 + x^2))$ for $0 \le T \le d/2$. | [ExactF.lean](Kondo/ExactF.lean#L45) |
| [`response_ground`](Challenge.lean#L329) | Interacting ground-state mixed correlation bound against the signed free bubble on any connected bipartite box. | [MixedR.lean](Kondo/MixedR.lean#L78) |
| [`modes_exist`](Challenge.lean#L359) | Existence of an orthonormal real eigenbasis for the one-body matrix $-J$. | [ModeTest.lean](Kondo/ModeTest.lean#L32) |
| [`direct_ground`](Challenge.lean#L361) | State-independent mixed-correlation, double-occupancy, and exchange bounds via one-body damped spectral integrals. | [ModeTest.lean](Kondo/ModeTest.lean#L49) |
| [`rkky_shift`](Challenge.lean#L393) | Coupling-path ground-energy comparison between $H(g,u) + (r - g^2) H_K^{\mathrm{RKKY}}$ and $H(0,u) + r H_K^{\mathrm{RKKY}}$. | [ShiftLaw.lean](Kondo/ShiftLaw.lean#L20) |
| [`rkky_near`](Challenge.lean#L399) | RKKY excess bound for any state within energy $q$ of the unrestricted minimum of $H(g,u)$. | [ShiftLaw.lean](Kondo/ShiftLaw.lean#L35) |
| [`rkky_ground`](Challenge.lean#L405) | RKKY excess bound specialized to half-filled ground states on connected bipartite boxes. | [ShiftLaw.lean](Kondo/ShiftLaw.lean#L57) |
| [`rkky_comparison`](Challenge.lean#L412) | Unconditional fixed-cutoff finite-volume energy and RKKY excess comparison. | [RKKYComp.lean](Kondo/RKKYComp.lean#L19) |
| [`gibbs_bound`](Challenge.lean#L432) | Positivity of partition functions, state normalization, half-filling projection, and internal energy bound $N T \log 8$. | [EntropyQ.lean](Kondo/EntropyQ.lean#L35) |
| [`rkky_thermal`](Challenge.lean#L441) | Finite-temperature RKKY excess bound in both canonical and symmetric grand ensembles. | [ThermR.lean](Kondo/ThermR.lean#L17) |
| [`ground_moment`](Challenge.lean#L452) | Ground-state weighted off-site staggered moment lower bound relative to $\frac{1}{12}\mathrm{offMass}(K)$. | [MomentLaw.lean](Kondo/MomentLaw.lean#L19) |
| [`thermal_moment`](Challenge.lean#L458) | Finite-temperature weighted off-site staggered moment lower bound in both ensembles. | [MomentLaw.lean](Kondo/MomentLaw.lean#L32) |
| [`slab_recovery`](Challenge.lean#L478) | Operator-norm recovery of $s_i^z$ and $S_i^z$ from the split-interval slab insertion $\mathrm{slab}_a(i)$. | [SlabOperator.lean](Kondo/SlabOperator.lean#L32) |
| [`honey_time`](Challenge.lean#L489) | $g$-uniform ground-state mixed correlation, Dirichlet, and short-time slab bounds on honeycomb ($0 < g \le 1$, $(L+3)g \ge 1$). | [UnifSpin.lean](Kondo/UnifSpin.lean#L62) |
| [`cube_frequencies`](Challenge.lean#L492) | Box-uniform resolvent column bound $q^2(s) \le 4/3$ and `kernelNorm ≤ 7/6` on $\pi$-flux cubic tori. | [CubeTime.lean](Kondo/CubeTime.lean#L20) |
| [`cube_time`](Challenge.lean#L494) | $g$-uniform ground-state spin-dynamics and slab bounds (`49/6`, `4370`) on $\pi$-flux cubic tori. | [CubeTime.lean](Kondo/CubeTime.lean#L24) |
| [`cube_grand_time`](Challenge.lean#L497) | Extension of `cube_time` to symmetric grand Gibbs states for $0 < T \le g/2$. | [CubeTime.lean](Kondo/CubeTime.lean#L33) |
| [`honey_grand_time`](Challenge.lean#L501) | Extension of `honey_time` to symmetric grand Gibbs states for $0 < T \le g/2$. | [CubeTime.lean](Kondo/CubeTime.lean#L42) |
| [`honey_frequencies`](Challenge.lean#L505) | Logarithmic resolvent column, kernel norm ($\le 0.338$), and tail integral bounds on honeycomb tori ($(L+3)s \ge 4000$). | [LogPoints.lean](Kondo/LogPoints.lean#L21) |
| [`cube_integrals`](Challenge.lean#L510) | Refined kernel norm ($\le 0.372$) and tail integral bounds on all $\pi$-flux cubic tori. | [LogPoints.lean](Kondo/LogPoints.lean#L33) |
| [`band_integral`](Challenge.lean#L514) | Free-mode `bandLoss` estimate in terms of $q^2(s)$ alone. | [LogPoints.lean](Kondo/LogPoints.lean#L43) |
| [`exchange_error_limit`](Challenge.lean#L528) | Vanishing of the weak-coupling error scale $E(g) = g \log^2(20/g) \to 0$ as $g \downarrow 0$. | [QComparison.lean](Kondo/QComparison.lean#L22) |
| [`honey_rkky`](Challenge.lean#L529) | Quantitative RKKY energy and moment control (`0.02664`, `0.05328`, `0.03552`) on honeycomb ($0 < g \le 2^{-22}$, $(L+3)g \ge 80000$). | [RKEstimate.lean](Kondo/RKEstimate.lean#L39) |
| [`cube_rkky`](Challenge.lean#L531) | Quantitative RKKY energy and moment control on all $\pi$-flux cubic tori ($0 < g \le 2^{-22}$). | [RKEstimate.lean](Kondo/RKEstimate.lean#L45) |
| [`honey_response`](Challenge.lean#L546) | Pointwise mixed response (`0.02606 g E`), Dirichlet (`0.085 g^2`), and quadratic slab (`5.83 g a^2`) bounds on honeycomb. | [CrossLaw.lean](Kondo/CrossLaw.lean#L24) |
| [`cube_response`](Challenge.lean#L548) | Pointwise mixed response (`0.02606 g E`), Dirichlet (`0.094 g^2`), and quadratic slab (`11.6 g a^2`) bounds on $\pi$-flux cube. | [CrossLaw.lean](Kondo/CrossLaw.lean#L34) |

### 6. Reflection positivity, Gaussian domination, dimer bounds, and modal inequalities

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`mirror_kernel`](Challenge.lean#L550) | Positive semidefiniteness of the cross-mirror block $K(\ell_i, r_j)$ of the cutoff free bubble. | [MirrorK.lean](Kondo/MirrorK.lean#L41) |
| [`mirror_energy`](Challenge.lean#L557) | Single-cut reflection inequality for `bentSpin` ground energies on the full local Hilbert space. | [MirrorClaim.lean](Kondo/MirrorClaim.lean#L49) |
| [`mirror_rkky`](Challenge.lean#L563) | Combined kernel positivity and single-cut `bentSpin` reflection bound allowing internal sign gauges. | [ReflectKernel.lean](Kondo/ReflectKernel.lean#L46) |
| [`cube_gaussian`](Challenge.lean#L574) | Full Gaussian domination $\min E(H_K^{\mathrm{RKKY}}) \le \min E(\mathrm{bentSpin}_f)$ on every $\pi$-flux cube. | [CubeReflect.lean](Kondo/CubeReflect.lean#L61) |
| [`cube_measurement`](Challenge.lean#L589) | Multi-output Gaussian measurement inequality for isotropic states on $\pi$-flux cubic boxes. | [MeasureLaw.lean](Kondo/MeasureLaw.lean#L46) |
| [`cube_readout`](Challenge.lean#L594) | Physical Kondo ground-state and thermal Gaussian readout inequality on $\pi$-flux cubic boxes. | [MeasPhys.lean](Kondo/MeasPhys.lean#L14) |
| [`honey_gaussian`](Challenge.lean#L603) | Asymptotic Gaussian domination for `bentSpin` on large honeycomb tori with field-independent threshold. | [HoneyBend.lean](Kondo/HoneyBend.lean#L13) |
| [`honey_readout`](Challenge.lean#L608) | Physical honeycomb ground-state and thermal Gaussian readout inequality with probe-independent threshold. | [HoneyRead.lean](Kondo/HoneyRead.lean#L14) |
| [`dimer_lower`](Challenge.lean#L619) | Dimer trial-state enhancement of the off-site weighted staggered moment above $\frac{1}{12}\mathrm{offMass}(K)$. | [DimLower.lean](Kondo/DimLower.lean#L33) |
| [`honey_dimer`](Challenge.lean#L625) | Explicit honeycomb excess $\ge 0.000037 N$ above $\frac{1}{12}\mathrm{offMass}(K)$ for $0 < g \le 2^{-22}$. | [DimResult.lean](Kondo/DimResult.lean#L15) |
| [`cube_dimer`](Challenge.lean#L631) | Explicit $\pi$-flux cubic excess $\ge 0.000009 N$ above $\frac{1}{12}\mathrm{offMass}(K)$ for $0 < g \le 2^{-22}$. | [DimResult.lean](Kondo/DimResult.lean#L45) |
| [`honey_modes`](Challenge.lean#L662) | Spectral modal inequality (`Readout.Modal`) in every exchange-Laplacian eigenbasis on large honeycomb tori. | [ModeFinal.lean](Kondo/ModeFinal.lean#L14) |
| [`cube_modes`](Challenge.lean#L666) | Spectral modal inequality (`Readout.Modal`) on every $\pi$-flux cubic torus. | [ModeFinal.lean](Kondo/ModeFinal.lean#L24) |
| [`physical_wall`](Challenge.lean#L681) | Direct interacting-fermion reflection positivity for ground energies and full partition traces with static spin fields. | [PhysWall.lean](Kondo/PhysWall.lean#L13) |
| [`slab_wall`](Challenge.lean#L691) | Construction of a single symmetric two-time transfer family $P(v)$ obeying reflection positivity across all signed cuts. | [SlabWall.lean](Kondo/SlabWall.lean#L16) |
| [`cube_slab`](Challenge.lean#L719) | Full-torus Gaussian domination for $P(v)$ on every $\pi$-flux cubic torus. | [CubeSlab.lean](Kondo/CubeSlab.lean#L54) |
| [`cube_mixed`](Challenge.lean#L727) | Zero-temperature interacting mixed infrared bound on $\pi$-flux cubic tori ($3g/4 + u/2 \le 1$, $0 < a \le 1/512$). | [CubeMixed.lean](Kondo/CubeMixed.lean#L57) |

### 7. Honeycomb zero-temperature RKKY Néel order

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`honey_fields`](Challenge.lean#L737) | Static slab Gaussian bound for small potentials on large honeycomb tori. | [HoneyFields.lean](Kondo/HoneyFields.lean#L20) |
| [`honey_edges`](Challenge.lean#L748) | Static slab Gaussian bound for antisymmetric oriented edge weights on large honeycomb tori. | [HoneyEdges.lean](Kondo/HoneyEdges.lean#L21) |
| [`honey_mixed`](Challenge.lean#L760) | Local interacting mixed infrared bound on large honeycomb tori, uniform over finite probes of fixed size. | [HoneyMixed.lean](Kondo/HoneyMixed.lean#L42) |
| [`honey_distance`](Challenge.lean#L764) | Equality of the honeycomb cell variance limit and pointwise infinite-distance staggered correlation limit $b$, with explicit rate. | [HoneyDistance.lean](Kondo/HoneyDistance.lean#L15) |
| [`honey_transfer`](Challenge.lean#L771) | Continuity of the common pointwise staggered limit $b$ under pointwise convergence of bulk spin limits ($0 < g_n \le 1$). | [HoneyTransfer.lean](Kondo/HoneyTransfer.lean#L16) |
| [`honey_infrared`](Challenge.lean#L780) | Joint exchange-Laplacian / walk-eigenbasis infrared lower bound for $b$ on honeycomb ($0 < g \le 2^{-22}$). | [HoneyInfrared.lean](Kondo/HoneyInfrared.lean#L15) |
| [`honey_kernel`](Challenge.lean#L803) | Tight numerical windows for honeycomb total mass $A$, diagonal $K_{xx}$, off-site sum $D$, and nearest-neighbor bond weight. | [HoneyKernel.lean](Kondo/HoneyKernel.lean#L16) |
| [`honey_dispersion`](Challenge.lean#L809) | Joint eigenbasis dispersion lower bounds and infrared mode-cutoff inequality (walk power $54000$). | [HoneyDispersion.lean](Kondo/HoneyDispersion.lean#L15) |
| [`honey_price`](Challenge.lean#L823) | Numerical reduction $b \ge 0.0542 - 0.2892\thinspace N^{-1}\sum_i \mathrm{cost}(e_i/D)$ on honeycomb. | [HoneyPrice.lean](Kondo/HoneyPrice.lean#L17) |
| [`honey_neel`](Challenge.lean#L838) | **Flagship honeycomb theorem:** existence of bulk spin limits and staggered correlation limit $0.0026 \le b \le 1/4$ at fixed $0 < g \le 2^{-22}$, $u = 0$. | [HoneyNeel.lean](Kondo/HoneyNeel.lean#L19) |

### 8. Cubic $\pi$-flux finite-temperature order, $O(g^2)$ transition window, Hubbard extension, and Curie bound

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`cube_thermal_mixed`](Challenge.lean#L850) | Finite-temperature symmetric grand-canonical mixed infrared bound on $\pi$-flux cubic tori ($(n+1)aT = 1$, $a \le 1/512$). | [CubeWarm.lean](Kondo/CubeWarm.lean#L18) |
| [`cube_thermal_sign`](Challenge.lean#L853) | Partition-function ratio $Z_{\mathrm{grand}} \le (N+1) Z_{\mathrm{can}}$ and weak staggered spin signs at all $T > 0$, $g, u \ge 0$. | [CubeSign.lean](Kondo/CubeSign.lean#L19) |
| [`cube_thermal_modes`](Challenge.lean#L857) | Positive-temperature modal spin inequality in any exchange-Laplacian eigenbasis ($0 < g \le 2^{-22}$, $0 < T \le g/40$). | [CubeThermalModes.lean](Kondo/CubeThermalModes.lean#L21) |
| [`cube_exchange_window`](Challenge.lean#L866) | Tight numerical bounds for the $\pi$-flux cubic cutoff kernel ($d \le 10^{-15}$), including a $1024$-site local block capturing $\ge 0.059105652$. | [CubeExchange.lean](Kondo/CubeExchange.lean#L16) |
| [`cube_grand_order`](Challenge.lean#L874) | Zero-field squared staggered magnetization $\ge 0.0004$ in symmetric grand trace for $0 < g \le 2^{-62}$, $0 < T \le g^2/160$. | [CubeGrandOrder.lean](Kondo/CubeGrandOrder.lean#L18) |
| [`cube_field_response`](Challenge.lean#L878) | Uniform finite-volume free-energy gain $\ge 0.00012 h$ per site in both canonical and grand ensembles ($0 < T \le g^2/160$). | [CubeFieldResponse.lean](Kondo/CubeFieldResponse.lean#L19) |
| [`cube_spontaneous`](Challenge.lean#L889) | Existence and ensemble equivalence of bulk free energy $f(g,u,T,h)$, existence of $m(g,u,T) \in [0, 1/2]$, and $m(g,0,T) \ge 0.00012$ for $T \le g^2/160$. | [CubeSpontaneous.lean](Kondo/CubeSpontaneous.lean#L17) |
| [`cube_heat_bound`](Challenge.lean#L896) | High-temperature vanishing $m(g,u,T) = 0$ for $T \ge 512$ ($3g/4 + u/2 \le 1$) and $T_c(g,0) \in [g^2/160, 512]$. | [CubeHeatBound.lean](Kondo/CubeHeatBound.lean#L17) |
| [`free_thermal_wick`](Challenge.lean#L916) | Exact imaginary-time free-fermion covariance and ordered thermal Wick recursion in the Kondo occupation space. | [WickPhysical.lean](Kondo/WickPhysical.lean#L28) |
| [`occupation_bound`](Challenge.lean#L925) | Volume-independent bound for skew solutions of an odd-source Wick equation with the equal-time free covariance. | [WickPhysical.lean](Kondo/WickPhysical.lean#L50) |
| [`free_thermal_ordered`](Challenge.lean#L935) | Skew Wick functional agreeing with the free thermal trace on all ordered even words (arbitrary order for distinct-site ties). | [WickOrderedAll.lean](Kondo/WickOrderedAll.lean#L53) |
| [`cube_thermal_scale`](Challenge.lean#L943) | Vanishing $m(g,0,T) = 0$ for $T \ge 2^{84} g^2$ ($0 < g \le 1$) and $T_c(g,0) \in [g^2/160, 2^{84} g^2]$ ($g \le 2^{-62}$). | [CubeThermalScale.lean](Kondo/CubeThermalScale.lean#L20) |
| [`cube_hubbard_order`](Challenge.lean#L945) | Persistence of $0.0004$ squared order and $m(g,u,T) \ge 0.00012$ for $0 < g \le 2^{-72}$, $0 \le u \le g/8$, $0 < T \le g^2/160$. | [RepOrder.lean](Kondo/RepOrder.lean#L21) |
| [`thermal_occupation_bound`](Challenge.lean#L951) | Mesh-, temperature-, and volume-uniform exponential moment bound $\lvert G(w) \rvert \le \lvert G(\varnothing)\rvert (2+r)^{\lvert w \rvert}$ on the imaginary-time grid. | [NoisePhysical.lean](Kondo/NoisePhysical.lean#L23) |
| [`cube_hubbard_scale`](Challenge.lean#L961) | Two-sided transition window $T_c(g,u) \in [g^2/160, 2^{84} g^2]$ for $0 < u \le 2^{-144}$ and $\sqrt{u} \le g \le 2^{-72}$. | [QuartScale.lean](Kondo/QuartScale.lean#L20) |
| [`cube_hubbard_window`](Challenge.lean#L966) | **Flagship repulsive cubic theorem:** two-sided window $T_c(g,u) \in [g^2/160, 2^{59} g^2]$ on $8u \le g \le 2^{-72}$ for every $0 \le u \le 2^{-75}$. | [BridgeWindow.lean](Kondo/BridgeWindow.lean#L21) |
| [`cube_curie_bound`](Challenge.lean#L971) | **Flagship high-temperature theorem:** $m(g,u,T) = 0$, sitewise Curie response $\lvert\langle S_i^z\rangle\rvert \le 256 b/T$, grand variance $\le 1024 N$, canonical/grand $O(N \log N)$ bound, and $\langle M(f_m)^2\rangle / N_m^2 \to 0$. | [SquareCurie.lean](Kondo/SquareCurie.lean#L22) |
| [`cube_thermal_sharp`](Challenge.lean#L987) | **Flagship $u = 0$ cubic theorem:** sharp upper threshold $m(g,0,T) = 0$ for $T \ge 2^{51} g^2$ and $T_c(g,0) \in [g^2/160, 2^{51} g^2]$ ($0 < g \le 2^{-62}$). | [SquareCurie.lean](Kondo/SquareCurie.lean#L47) |

## Verification and reproduction

All 1,789 Lean source files, toolchain pins (`Lean 4.36.0`, `Mathlib v4.36.0`),
and [`comparator.json`](comparator.json) were verified in an isolated clean
x86-64 Linux run (`16` vCPU, `32 GiB` cgroup limit) starting from an empty
`.lake/build` directory
([`docs/verification/clean-build-comparator.log`](docs/verification/clean-build-comparator.log)):

* **Clean build and full declaration audit (`scripts/check.sh`):** built
  `Challenge` (114 expected `sorry` slot warnings only) and all 1,786 `Solution`
  modules with 0 warnings; verified axioms for all 114 targets (`propext`,
  `Classical.choice`, `Quot.sound` only); and audited all **15,501 kernel
  declarations** in `Solution` (12,701 theorems, 2,479 definitions) plus all
  **181 named model declarations** (173 definitions in `comparator.json` plus
  8 type abbreviations) via [`scripts/Interface.lean`](scripts/Interface.lean).
* **Dual-kernel Lake Comparator replay (`scripts/compare.sh`):** inside
  `bubblewrap`, both the pinned `con-ron` kernel (`--jobs=2 --verified`,
  SHA-256 `ef724495...`, accepting **79,244 exported declarations**) and Lean's
  default kernel independently accepted `Solution` (`Your solution is okay!`).
  Total clean elapsed time: `4,566 s` (`1:16:05` reported by GNU `time`), peak cgroup RAM
  `26,135,343,104` bytes (`24.34 GiB`), single-process peak RSS `7.64 GiB`.

To check the static metadata, source hygiene, module graph, and SHA-256
manifest offline, and to reproduce the full Linux build and dual-kernel
comparison on a fresh checkout:

```sh
python3 -B scripts/check.py --manifest
lake exe cache get
bash scripts/check.sh
CON_RON=/absolute/path/to/pinned/con-ron bash scripts/compare.sh
```

See [`docs/Verification.md`](docs/Verification.md) for full fingerprints,
Palomar static preflight results, and platform notes, and
[`docs/Proof.md`](docs/Proof.md) for the mathematical roadmap across all
1,785 modules in `Kondo/`.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
