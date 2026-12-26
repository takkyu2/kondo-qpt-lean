module
public import Mathlib
@[expose] public section
noncomputable section
open Classical Matrix Finset
open scoped BigOperators
namespace Kondo
/-!
The local basis, in order, is ↑⇓, ↓⇑, ↑⇑, ↓⇓, ∅⇑, ∅⇓, ↑↓⇑, ↑↓⇓.
In a doublon up is created on the left. False is up, true is down.
All observables in the statements have real matrices. Energies are in units of t.
-/
abbrev Orb := Fin 8
abbrev Atom := Matrix Orb Orb ℝ
abbrev Config (V : Type) := V → Orb
abbrev Op (V : Type) := Matrix (Config V) (Config V) ℝ
def E (i j : Orb) : Atom := Matrix.single i j 1
def lower : Bool → Atom
  | false => E 5 0 + E 4 2 + E 1 6 + E 3 7
  | true => E 4 1 + E 5 3 - E 2 6 - E 0 7
def raiseS : Atom := E 2 0 + E 1 3 + E 4 5 + E 6 7
def locZ : Atom := (1/2 : ℝ) • (raiseS * raiseSᵀ - raiseSᵀ * raiseS)
def elZ : Atom := (1/2 : ℝ) •
  ((lower false)ᵀ * lower false - (lower true)ᵀ * lower true)
def raiseC : Atom := (lower false)ᵀ * lower true
def exchange : Atom := elZ * locZ +
  (1/2 : ℝ) • (raiseC * raiseSᵀ + raiseCᵀ * raiseS)
def singlet : Atom := (1/2 : ℝ) • (E 0 0 + E 1 1 - E 0 1 - E 1 0)
def charge : Atom := E 6 6 + E 7 7 - E 4 4 - E 5 5
def parity (b : Orb) : ℝ := if b.val < 4 then -1 else 1
variable {V : Type} [Fintype V]
def atSite (i : V) (A : Atom) : Op V := .of fun x y => if Function.update x i (y i) = y then A (x i) (y i) else 0
def jw (o : V → ℕ) (i : V) : Op V := diagonal fun x => ∏ j : V, if o j < o i then parity (x j) else 1
def c (o : V → ℕ) (i : V) (s : Bool) : Op V := jw o i * atSite i (lower s)
def totalQ (V : Type) [Fintype V] : Op V := ∑ i : V, atSite i charge
def M (η : V → ℝ) : Op V := ∑ i : V, η i • atSite i locZ
/-- Directed sum over a real symmetric hopping matrix, zero diagonal. -/
def kinetic (o : V → ℕ) (J : V → V → ℝ) : Op V := -∑ i : V, ∑ j : V, ∑ s : Bool, J i j • ((c o i s)ᵀ * c o j s)
/-- J_H = 0. The Hubbard convention adds u(n−1)²/2. -/
def H (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) : Op V := kinetic o J + ∑ i : V, atSite i (g • exchange + (u/2) • (charge * charge))
def P (i : V) : Op V := atSite i singlet
def Q (i : V) : Op V := atSite i (charge * charge)
def T (i : V) : Op V := 1 - P i - Q i
def meanSinglet (ω : Op V →ₗ[ℝ] ℝ) : ℝ := (∑ i : V, ω (P i)) / Fintype.card V
def meanChargeSq (ω : Op V →ₗ[ℝ] ℝ) : ℝ := (∑ i : V, ω (Q i)) / Fintype.card V
def meanTriplet (ω : Op V →ₗ[ℝ] ℝ) : ℝ := (∑ i : V, ω (T i)) / Fintype.card V
/-- Real part of a density-matrix state on real observables. -/
def State (ω : Op V →ₗ[ℝ] ℝ) : Prop := ω 1 = 1 ∧ (∀ A, ω Aᵀ = ω A) ∧ (∀ A, 0 ≤ ω (Aᵀ * A))
def Half (ω : Op V →ₗ[ℝ] ℝ) : Prop := State ω ∧ ω (totalQ V * totalQ V) = 0
def Ground (A : Op V) (ω : Op V →ₗ[ℝ] ℝ) : Prop := Half ω ∧ ∀ ρ, Half ρ → ω A ≤ ρ A
def expect (v : Config V → ℝ) : Op V →ₗ[ℝ] ℝ where
  toFun A := (v ⬝ᵥ A *ᵥ v) / (v ⬝ᵥ v)
  map_add' A B := by rw [add_mulVec, dotProduct_add, add_div]
  map_smul' a A := by simp [smul_mulVec, dotProduct_smul, mul_div_assoc]
def total (V : Type) [Fintype V] (X : Atom) : Op V := ∑ i, atSite i X
def plus : Atom := raiseS + raiseC
def axial : Atom := locZ + elZ
def SpinZero (v : Config V → ℝ) : Prop := total V plus *ᵥ v = 0 ∧ (total V plus)ᵀ *ᵥ v = 0 ∧ total V axial *ᵥ v = 0
def Sector (ω : Op V →ₗ[ℝ] ℝ) (q : ℝ) : Prop := State ω ∧ ∀ A, ω (totalQ V * A) = q * ω A
/-- A normalized, unique, half-filled spin singlet. All states, including mixed
states, obey the gap inequalities. The charge convention is centered at one. -/
def Insulator (A : Op V) (d u : ℝ) : Prop := 0 < d ∧ ∃ (e : ℝ) (v : Config V → ℝ),
    v ⬝ᵥ v = 1 ∧ A *ᵥ v = e • v ∧ totalQ V *ᵥ v = 0 ∧ SpinZero v ∧
    Ground A (expect v) ∧ (∀ ρ, Ground A ρ → ρ = expect v) ∧
    (∀ ρ, State ρ → e + (3*d/4) * (1 - ρ (vecMulVec v v)) ≤ ρ A) ∧
    (∀ ρ, Half ρ → e + d * (1 - ρ (vecMulVec v v)) ≤ ρ A) ∧
    (∀ q : ℝ, q ≠ 0 → ∀ ρ, Sector ρ q → e + (3*d/4 + u/2) * |q| ≤ ρ A)
def loss (r z : ℝ) := z*r/(3*r^2-4*z)
def tripZero : Atom := (1/2:ℝ) • (E 0 0 + E 1 1 + E 0 1 + E 1 0)
variable {D : Type} [Fintype D]
def bonds (f : V → D → V) (w : V → D → ℝ) (i j : V) : ℝ := ∑ a, if f i a = j then w i a else 0
/-- Zero flux. False and true are A and B. The cell period is L+3. -/
abbrev Honey (L : ℕ) := Bool × ZMod (L+3) × ZMod (L+3)
def honeyStep {L : ℕ} (x : Honey L) (a : Fin 3) : Honey L := (!x.1, x.2.1 + (if a = 1 then (if x.1 then 1 else -1) else 0),
    x.2.2 + (if a = 2 then (if x.1 then 1 else -1) else 0))
def honeyJ (L : ℕ) := bonds (@honeyStep L) (fun _ _ => 1)
def honeyColor {L : ℕ} (x : Honey L) : ℝ := if x.1 then -1 else 1
/-- Period 4m+6. A direction consists of an axis and a sign (true for +). -/
abbrev Axis := Fin 3
abbrev Period (m : ℕ) := ZMod (4*m+6)
abbrev Cube (m : ℕ) := Axis → Period m
def delta {m : ℕ} (d : Axis × Bool) : Cube m := Pi.single d.1 (if d.2 then 1 else -1)
def step {m : ℕ} (x : Cube m) (d : Axis × Bool) : Cube m := x + delta d
def stagger {m : ℕ} (t : Period m) : ℝ := if t.val % 2 = 0 then 1 else -1
def gauge {m : ℕ} (x : Cube m) (a : Axis) : ℝ := ∏ b : Axis, if b < a then stagger (x b) else 1
def cubeJ (m : ℕ) := bonds (@step m) (fun x d => gauge x d.1)
def cubeColor {m : ℕ} (x : Cube m) : ℝ := ∏ b : Axis, stagger (x b)
def ordering (V : Type) [Fintype V] : V → ℕ := fun x => (Fintype.equivFin V x).val
/-- The exchange has energies −3/4, 1/4, 0 on the singlet, triplet and charge sectors. -/
theorem exchange_split :
    exchange = (1/4 : ℝ) • (1 - charge * charge) - singlet := by sorry
/-- The local electron spin is maximally mixed in the singlet. -/
theorem singlet_sandwich (s t : Bool) :
    singlet * ((lower s)ᵀ * lower t) * singlet =
      if s = t then (1/2 : ℝ) • singlet else 0 := by sorry
/-- The ordered annihilators anticommute, also on non-neighbouring sites. -/
theorem car (o : V → ℕ) (ho : Function.Injective o) (i j : V) (s t : Bool) :
    c o i s * c o j t + c o j t * c o i s = 0 := by sorry
/-- Mixed CAR in the full Fock space with the local spins present. -/
theorem car_mixed (o : V → ℕ) (ho : Function.Injective o) (i j : V) (s t : Bool) :
    c o i s * (c o j t)ᵀ + (c o j t)ᵀ * c o i s =
      if i = j ∧ s = t then 1 else 0 := by sorry
variable {m : ℕ}
/-- Every oriented plaquette, including the periodic seams, has flux π. -/
theorem plaquette (x : Cube m) (a b : Axis × Bool) (h : a.1 ≠ b.1) :
    cubeJ m x (step x a) * cubeJ m (step x a) (step (step x a) b) *
    cubeJ m (step (step x a) b) (step x b) * cubeJ m (step x b) x = -1 := by sorry
/-- Existence for the canonical variational problem on the specified Fock space. -/
theorem ground_exists (A : Op V) : ∃ ω, Ground A ω := by sorry
/-- A nonperturbative joint bound on spin and charge excitations, averaged over sites.
Here z bounds the sum of squared hopping coefficients out of each site. -/
theorem ground_budget {ω : Op V →ₗ[ℝ] ℝ} (o : V → ℕ) (J : V → V → ℝ)
    (g u z : ℝ) [Nonempty V] (ho : Function.Injective o) (hj : ∀ i, J i i = 0) (hs : ∀ i j, J i j = J j i)
    (hr : ∀ i, (∑ j, J i j ^ 2) ≤ z) (hg : 0 < g) (hz : 27*z ≤ g^2) (hω : Ground (H o J g u) ω) :
    13*g^2 * (meanChargeSq ω + meanTriplet ω) +
      (39*g*u/2) * meanChargeSq ω ≤ 27*z * meanSinglet ω := by sorry
/-- Uniform weighted singlet estimate for centered repulsion. -/
theorem singlet_weight {ω : Op V →ₗ[ℝ] ℝ} (o : V → ℕ) (J : V → V → ℝ)
    (g u z : ℝ) [Nonempty V] (ho : Function.Injective o) (hj : ∀ i, J i i = 0) (hs : ∀ i j, J i j = J j i)
    (hr : ∀ i, (∑ j, J i j ^ 2) ≤ z) (hg : 0 < g) (hu : 0 ≤ u) (hz : 27*z ≤ g^2) (hω : Ground (H o J g u) ω) :
    13*g^2 / (13*g^2+27*z) ≤ meanSinglet ω := by sorry
/-- Honeycomb, all periods L+3. The last interval refers to energy per site. -/
theorem honey_strong (L : ℕ) (g u : ℝ) (hg : 9 ≤ g) (hu : 0 ≤ u)
    (ω : Op (Honey L) →ₗ[ℝ] ℝ) (hw : Ground (H (ordering _) (honeyJ L) g u) ω) :
    13/14 ≤ meanSinglet ω ∧
    meanChargeSq ω + meanTriplet ω + u/g * meanChargeSq ω ≤ 1/14 ∧
    -(27/(13*g)) ≤ ω (H (ordering _) (honeyJ L) g u) / Fintype.card (Honey L) + 3*g/4 ∧
    ω (H (ordering _) (honeyJ L) g u) / Fintype.card (Honey L) + 3*g/4 ≤ 0 := by sorry
/-- Cubic π flux, all periods 4m+6. -/
theorem cube_strong (m : ℕ) (g u : ℝ) (hg : 18 ≤ g) (hu : 0 ≤ u) (ω : Op (Cube m) →ₗ[ℝ] ℝ)
    (hw : Ground (H (ordering _) (cubeJ m) g u) ω) :
    26/27 ≤ meanSinglet ω ∧
    meanChargeSq ω + meanTriplet ω + u/g * meanChargeSq ω ≤ 1/27 ∧
    -(54/(13*g)) ≤ ω (H (ordering _) (cubeJ m) g u) / Fintype.card (Cube m) + 3*g/4 ∧
    ω (H (ordering _) (cubeJ m) g u) / Fintype.card (Cube m) + 3*g/4 ≤ 0 := by sorry
open MeasureTheory
/-- The free one-body Hamiltonian is −J. -/
def freeA (J : V → V → ℝ) (s : ℝ) : Matrix V V ℂ := (Complex.I * s) • (1 : Matrix V V ℂ) + Matrix.of (fun i j => (J i j : ℂ))
def freeR (J : V → V → ℝ) (s : ℝ) : Matrix V V ℂ := (freeA J s)⁻¹
def bipartite (J : V → V → ℝ) (η : V → ℝ) : Prop := (∀ i, η i * η i = 1) ∧ ∀ i j, J i j ≠ 0 → η i = -η j
def freeTail (J : V → V → ℝ) (d : ℝ) (i j : V) : ℝ := ∫ s in Set.Ioi d, ‖freeR J s i j‖^2
def freeK (J : V → V → ℝ) (d : ℝ) (i j : V) : ℝ := (((2:ℕ):ℝ) * freeTail J d i j - freeTail J (((2:ℕ):ℝ)*d) i j) / (((2:ℕ):ℝ)*Real.pi)
def bubbleTail (J : V → V → ℝ) (d : ℝ) (i j : V) : ℝ := ∫ s in Set.Ioi d, (freeR J s i j * freeR J s j i).re
def bubbleK (J : V → V → ℝ) (d : ℝ) (i j : V) : ℝ :=
  (((2:ℕ):ℝ) * bubbleTail J d i j - bubbleTail J (((2:ℕ):ℝ)*d) i j) / (((2:ℕ):ℝ)*Real.pi)
variable {J : V → V → ℝ} {η : V → ℝ} {s d z : ℝ}
theorem free_unit (h : ∀ i j, J i j = J j i) (hs : 0 < s) :
    IsUnit (freeA J s).det := by sorry
theorem bubble_sign (h : ∀ i j, J i j = J j i) (hb : bipartite J η) (hs : 0 < s) (i j : V) :
    freeR J s i j * freeR J s j i = -((η i * η j : ℝ) : ℂ) * (‖freeR J s i j‖^2 : ℝ) := by sorry
theorem tail_integrable (h : ∀ i j, J i j = J j i) (hd : 0 < d) (i j : V) :
    IntegrableOn (fun s => ‖freeR J s i j‖^2) (Set.Ioi d) := by sorry
theorem cutoff_kernel (h : ∀ i j, J i j = J j i) (hb : bipartite J η) (hd : 0 < d) :
    (∀ i j, bubbleK J d i j = -(η i * η j) * freeK J d i j) ∧
    (∀ i j, 0 ≤ freeK J d i j) ∧
    (∀ i j, J i j ≠ 0 → 0 < freeK J d i j) ∧
    (∀ j, (∑ i, freeK J d i j) ≤ 1/(Real.pi*d)) := by sorry
/-- Uniform tightness at fixed cutoff from a bound on the second spatial moment. -/
theorem cutoff_spread (h : ∀ i j, J i j = J j i) (hd : 0 < d) (hr : ∀ i, (∑ k, |J i k|) ≤ z) (j : V) (f : V → ℝ)
    (hf : ∀ i k, J i k ≠ 0 → |f k - f i| ≤ 1) (hj : f j = 0) :
    (∑ i, (f i)^2 * freeK J d i j) ≤ z^2/(3*Real.pi*d^3) := by sorry
theorem honey_edge_lower (L : ℕ) (d : ℝ) (hd : 0 < d) (hdz : d ≤ 3/2) (x : Honey L) (a : Fin 3) :
    2/(405*Real.pi) ≤ bubbleK (honeyJ L) d x (honeyStep x a) := by sorry
theorem cube_edge_lower (m : ℕ) (d : ℝ) (hd : 0 < d) (hdz : d ≤ 3) (x : Cube m) (a : Axis × Bool) :
    1/(1620*Real.pi) ≤ bubbleK (cubeJ m) d x (step x a) := by sorry
def comm {ι : Type} [Fintype ι] (A B : Matrix ι ι ℝ) := A * B - B * A
theorem half_iff {ω : Op V →ₗ[ℝ] ℝ} : Half ω ↔ Sector ω 0 := by sorry
theorem charge_H (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) :
    totalQ V * H o J g u = H o J g u * totalQ V := by sorry
theorem plus_H (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) :
    total V plus * H o J g u = H o J g u * total V plus := by sorry
theorem total_su (V : Type) [Fintype V] :
    comm (total V plus) (total V plus)ᵀ = (2:ℝ) • total V axial := by sorry
/-- The exact magnetic double commutator in the half-filled model. -/
theorem f_sum (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (f : V → ℝ) :
    comm (M f) (comm (H o J g u) (M f)) =
      ∑ i, (f i ^ 2 * (g/2)) • (P i - atSite i tripZero) := by sorry
/-- Nonzero hopping, unique singlet and simultaneous spin and charge estimates.
The sufficient condition on g grows as the square root of the volume. -/
theorem finite_both [Nonempty V] (o : V → ℕ) (J : V → V → ℝ) (g u z : ℝ)
    (ho : Function.Injective o) (hj : ∀ i, J i i = 0) (hs : ∀ i j, J i j = J j i)
    (hzr : ∀ i, (∑ j, J i j ^ 2) ≤ z) (hu : 0 ≤ u) (hg : 0 < g) (hvol : 16*((Fintype.card V:ℝ)+2)*z < 9*g^2) :
    let d := g/2 - 4/3 * loss (g/2) z * ((Fintype.card V:ℝ)-1)
    Insulator (H o J g u) d u ∧
    ∀ f : V → ℝ, ∀ ω, Ground (H o J g u) ω →
      ω (M f) = 0 ∧ 4*d*ω (M f * M f) ≤ g * ∑ i, f i^2 := by sorry
/-- A volume-independent insulating regime for arbitrary real symmetric
hopping with bounded absolute row sums, including both flux choices. -/
theorem uniform_both (o : V → ℕ) (J : V → V → ℝ) (g u z : ℝ)
    (ho : Function.Injective o) (hs : ∀ i j, J i j = J j i) (hz : ∀ i, (∑ j, |J i j|) ≤ z) (hz0 : 0 ≤ z)
    (hu : 0 ≤ u) (hg : 0 < g) (hbig : 155*z ≤ g) :
    let d := g - 45*z
    Insulator (H o J g u) d u ∧
    ∀ f : V → ℝ, ∀ ω, Ground (H o J g u) ω →
      ω (M f) = 0 ∧ 4*d*ω (M f * M f) ≤ g * ∑ i, f i^2 := by sorry
theorem honey_uniform (g u : ℝ) (hg : 9 ≤ g) (hu : 0 ≤ u) (L : ℕ) :
    Insulator (H (ordering _) (honeyJ L) g u) (g-177/20) u := by sorry
theorem cube_uniform (g u : ℝ) (hg : 18 ≤ g) (hu : 0 ≤ u) (m : ℕ) :
    Insulator (H (ordering _) (cubeJ m) g u) (g-177/10) u := by sorry
open Filter Topology
def zz (ω : Op V →ₗ[ℝ] ℝ) (i j : V) : ℝ := ω (atSite i locZ * atSite j locZ)
/-- First take a common volume subsequence for every fixed pair of sites. -/
def SpinLimit {D : Type} (V : ℕ → Type) [∀ n, Fintype (V n)] (π : ∀ n, D → V n) (K : ∀ n, Op (V n)) (W : D → D → ℝ) : Prop :=
  ∃ (ω : ∀ n, Op (V n) →ₗ[ℝ] ℝ) (φ : ℕ → ℕ),
    (∀ n, Ground (K n) (ω n)) ∧ StrictMono φ ∧
    ∀ i j, Tendsto (fun n => zz (ω (φ n)) (π (φ n) i) (π (φ n) j)) atTop (𝓝 (W i j))
def SpinDecay {D : Type} (V : ℕ → Type) [∀ n, Fintype (V n)] (π : ∀ n, D → V n) (K : ∀ n, Op (V n)) (B : ℝ) : Prop :=
  (∃ W, SpinLimit V π K W) ∧ ∀ W, SpinLimit V π K W → ∀ i,
    Summable (fun j => W i j ^ 2) ∧ (∑' j, W i j ^ 2) ≤ B ∧
    Tendsto (W i) cofinite (𝓝 0)
def honeyMod (L : ℕ) (i : Bool × ℤ × ℤ) : Honey L := (i.1,i.2.1,i.2.2)
def cubeMod (m : ℕ) (i : Axis → ℤ) : Cube m := fun a => i a
theorem honey_decay (g u : ℝ) (hg : 9 ≤ g) (hu : 0 ≤ u) :
    SpinDecay Honey honeyMod (fun L => H (ordering _) (honeyJ L) g u) (g/(16*(g-177/20))) := by sorry
theorem cube_decay (g u : ℝ) (hg : 18 ≤ g) (hu : 0 ≤ u) :
    SpinDecay Cube cubeMod (fun m => H (ordering _) (cubeJ m) g u) (g/(16*(g-177/10))) := by sorry
theorem sectors_exist (V : Type) [Fintype V] (k : ℕ) (hk : k ≤ Fintype.card V) : (∃ ω : Op V →ₗ[ℝ] ℝ, Sector ω (k:ℝ)) ∧
    (∃ ω : Op V →ₗ[ℝ] ℝ, Sector ω (-(k:ℝ))) := by sorry
/-- Grand-canonical plateau, including competitors with charge fluctuations.
Inside the open interval only the canonical ground state minimizes. -/
theorem charge_plateau (o : V → ℕ) (J : V → V → ℝ) (g u d : ℝ)
    (hs : ∀ i j, J i j = J j i) (hu : 0 ≤ u) (hi : Insulator (H o J g u) d u)
    (ω ρ : Op V →ₗ[ℝ] ℝ) (h : Ground (H o J g u) ω) (hρ : State ρ) (μ : ℝ) (hm : |μ| < 3*d/4+u/2) :
    let A := H o J g u
    ω A + (3*d/4+u/2)*|ρ (totalQ V)| ≤ ρ A ∧
    (ρ (A - μ • totalQ V) ≤ ω (A - μ • totalQ V) ↔ ρ = ω) := by sorry
def LocalResponse (ω : Op V →ₗ[ℝ] ℝ) (p g d : ℝ) : Prop := (∀ i, p ≤ ω (P i)) ∧ ∀ f : V → ℝ,
    ω (M f) = 0 ∧ ((4:ℕ):ℝ)*d*ω (M f * M f) ≤ g * ∑ i, f i^2
theorem honey_local (L : ℕ) (g u : ℝ) (hg : 9 ≤ g) (hu : 0 ≤ u)
    (ω : Op (Honey L) →ₗ[ℝ] ℝ) (hw : Ground (H (ordering _) (honeyJ L) g u) ω) :
    LocalResponse ω (13/14) g (g-177/20) := by sorry
theorem cube_local (m : ℕ) (g u : ℝ) (hg : 18 ≤ g) (hu : 0 ≤ u)
    (ω : Op (Cube m) →ₗ[ℝ] ℝ) (hw : Ground (H (ordering _) (cubeJ m) g u) ω) :
    LocalResponse ω (26/27) g (g-177/10) := by sorry
/-- Simplicity and strict signs in a single box. The gap and the
magnitudes of the correlations may depend on that box. -/
def FiniteLaw (A : Op V) (η : V → ℝ) : Prop := (∃ d, Insulator A d 0) ∧
    ∀ ω, Ground A ω →
    (∀ ρ, State ρ → ω A ≤ ρ A ∧ (ρ A = ω A → ρ = ω)) ∧
    ∀ i j, 0 < η i * η j * zz ω i j ∧
      η i * η j * ω (atSite i locZ * atSite j elZ) < 0 ∧
      0 < η i * η j * ω (atSite i elZ * atSite j elZ)
theorem bipartite_finite (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u : ℝ)
    (ho : Function.Injective o) (hs : ∀ i j, J i j = J j i) (hb : bipartite J η)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j) (hg : 0 < g) (hu : 0 ≤ u) : FiniteLaw (H o J g u) η := by sorry
theorem honey_finite (L : ℕ) (g u : ℝ) (hg : 0 < g) (hu : 0 ≤ u) :
    FiniteLaw (H (ordering _) (honeyJ L) g u) honeyColor := by sorry
theorem cube_finite (m : ℕ) (g u : ℝ) (hg : 0 < g) (hu : 0 ≤ u) :
    FiniteLaw (H (ordering _) (cubeJ m) g u) cubeColor := by sorry
/-- Correlations tested by any finite list of sites, with repetitions allowed. -/
def SpinForm {D : Type} (W : D → D → ℝ) : Prop := (∀ i, W i i = 1/((4:ℕ):ℝ)) ∧ (∀ i j, W i j = W j i) ∧
  (∀ i j, |W i j| ≤ 1/((4:ℕ):ℝ)) ∧
  ∀ (I : Type) [Fintype I] (p : I → D) (f : I → ℝ),
    0 ≤ ∑ i, ∑ j, f i * f j * W (p i) (p j)
def honeySign (x : Bool × ℤ × ℤ) : ℝ := if x.1 then -1 else 1
def cubeSign (x : Axis → ℤ) : ℝ := ∏ a, if (x a : ZMod 2) = 0 then (1:ℝ) else -1
def honeyShift (x : ℤ × ℤ) (i : Bool × ℤ × ℤ) := (i.1,i.2 + x)
theorem honey_bulk (g u : ℝ) (hg : 0 < g) (hu : 0 ≤ u) :
    let K := fun L => H (ordering _) (honeyJ L) g u
    (∃ W, SpinLimit Honey honeyMod K W) ∧
    ∀ W, SpinLimit Honey honeyMod K W → SpinForm W ∧
      (∀ i j, 0 ≤ honeySign i * honeySign j * W i j) ∧
      ∀ x i j, W (honeyShift x i) (honeyShift x j) = W i j := by sorry
theorem cube_bulk (g u : ℝ) (hg : 0 < g) (hu : 0 ≤ u) :
    let K := fun m => H (ordering _) (cubeJ m) g u
    (∃ W, SpinLimit Cube cubeMod K W) ∧
    ∀ W, SpinLimit Cube cubeMod K W → SpinForm W ∧
      (∀ i j, 0 ≤ cubeSign i * cubeSign j * W i j) ∧
      ∀ x i j, W (i+x) (j+x) = W i j := by sorry
/-- R by R cells, containing both honeycomb sites in each cell. -/
def square (R : ℕ) : Finset (ℤ × ℤ) := (range R ×ˢ range R).image (fun p => ((p.1:ℤ),(p.2:ℤ)))
def meanSq (R : ℕ) (f : ℤ × ℤ → ℝ) : ℝ := (∑ x ∈ square R, f x) / (R:ℝ)^2
def smear (R : ℕ) (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : ℝ := meanSq R fun y => meanSq R fun z => f (x + y - z)
/-- Correlation of the two averages within cells, staggered by sublattice. -/
def honeyCell (W : Bool × ℤ × ℤ → Bool × ℤ × ℤ → ℝ) (x : ℤ × ℤ) : ℝ :=
  ∑ s : Bool, ∑ t : Bool, (honeySign (s,x) / ((2:ℕ):ℝ)) * (honeySign (t,0) / ((2:ℕ):ℝ)) * W (s,x) (t,0)
theorem honey_variance (g u : ℝ) (hg : 0 < g) (hu : 0 ≤ u) (W : Bool × ℤ × ℤ → Bool × ℤ × ℤ → ℝ)
    (hW : SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) g u) W) :
    ∃ b, 0 ≤ b ∧ b ≤ 1/4 ∧ (∀ m : ℕ, 0 < m → b ≤ smear m (honeyCell W) 0) ∧
      Tendsto (fun n : ℕ => smear n (honeyCell W) 0) atTop (𝓝 b) := by sorry
theorem honey_block_decay (g u : ℝ) (hg : 9 ≤ g) (hu : 0 ≤ u) (W : Bool × ℤ × ℤ → Bool × ℤ × ℤ → ℝ)
    (hW : SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) g u) W) :
    (∀ R : ℕ, 0 < R → 0 ≤ smear R (honeyCell W) 0 ∧
      smear R (honeyCell W) 0 ≤ (g/(8*(g-177/20)))/(R:ℝ)^2) ∧
    Tendsto (fun R => smear R (honeyCell W) 0) atTop (𝓝 0) := by sorry
def signBit (p : Bool) : ℝ := if p then -1 else 1
def anti {ι : Type} [Fintype ι] (A B : Matrix ι ι ℝ) := A * B + B * A
def Kforce (s : Bool) : Atom := comm (lower s) exchange
def Kspin (s : Bool) : Atom := comm (locZ * lower s) exchange
def torque : Atom := comm locZ exchange
def Kcost (s : Bool) := (((3:ℕ):ℝ)/((16:ℕ):ℝ):ℝ) • (1 : Atom) - (1/((2:ℕ):ℝ):ℝ) • exchange +
    (signBit s/((4:ℕ):ℝ)) • (locZ * charge)
theorem Kforce_gram (s : Bool) : anti (Kforce s)ᵀ (Kforce s) = Kcost s := by sorry
theorem Kspin_gram (s : Bool) : anti (Kspin s)ᵀ (Kspin s) = (1/4:ℝ) • Kcost s := by sorry
theorem torque_gram : torqueᵀ * torque = (1/8:ℝ) • (1 - charge * charge - (4:ℝ) • (elZ * locZ)) := by sorry
theorem short_time (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (ho : Function.Injective o)
    (hs : ∀ i j, J i j = J j i) (i : V) :
    ∑ s : Bool, ((if s then (-1:ℝ) else 1)/16) •
      (anti (comm (H o J g u) (c o i s)ᵀ) (c o i s) -
        anti (comm (H o J g u) (c o i s)) (c o i s)ᵀ) =
      (g/8) • atSite i locZ - (u/4) • atSite i elZ := by sorry
def fermi (T x : ℝ) := if T = 0 then (if x < 0 then 1 else if x = 0 then 1/((2:ℕ):ℝ) else 0)
  else (1 + Real.exp (x/T))⁻¹
def poleDen (s x : ℝ) : ℂ := Complex.I * s - x
def poleReal (x s : ℝ) := ((poleDen s x)⁻¹).re
def cutF (d x : ℝ) : ℝ := 1/((2:ℕ):ℝ) +
  (((2:ℕ):ℝ)*(∫ s in Set.Ioi d, poleReal x s) - ∫ s in Set.Ioi (((2:ℕ):ℝ)*d), poleReal x s) / Real.pi
theorem sharp_cut_error {d T : ℝ} (hd : 0 < d) (ht : 0 ≤ T) (htd : T ≤ d/2) (x : ℝ) :
    |fermi T x - cutF d x| ≤ d^2/(2*(d^2+x^2)) := by sorry
def Resp.len {I : Type} [Fintype I] (x : I → ℂ) := Real.sqrt (∑ i, ‖x i‖^2)
def Levels.tails (d : ℝ) (f : ℝ → ℝ) :=
  (((2:ℕ):ℝ)*(∫ s in Set.Ioi d, f s) - ∫ s in Set.Ioi (((2:ℕ):ℝ)*d), f s) / Real.pi
open Resp Levels
def turn (s : Bool) := if s then raiseS else raiseSᵀ
def qSq (J : V → V → ℝ) (i : V) (s : ℝ) := ∑ y, ‖freeR J s y i‖ ^ 2
def leading (J : V → V → ℝ) (η f : V → ℝ) (d : ℝ) (i : V) := ∑ y, η i * η y * freeK J d y i * f y
def kernelNorm (J : V → V → ℝ) (d : ℝ) (i : V) := ∑ y, freeK J d y i
def lowLoss (J : V → V → ℝ) (d m k : ℝ) (i : V) := ((d+m)*(d/((2:ℕ):ℝ)+k)/((2:ℕ):ℝ)) * qSq J i d
def lossR (J : V → V → ℝ) (d m k : ℝ) (i : V) := lowLoss J d m k i + (k*m)*tails d (fun s => qSq J i s/s)
def spinPatch (ω : Op V →ₗ[ℝ] ℝ) (o : V → ℕ) (g : ℝ) (j : V) (t : Bool) (x : V) :=
  (g/((2:ℕ):ℝ)) * ω ((c o x t)ᵀ * atSite j (comm locZ (turn t)) * c o j (!t))
def patchNorm (ω : Op V →ₗ[ℝ] ℝ) (o : V → ℕ) (g : ℝ) (j : V) (t : Bool) := len fun x => (spinPatch ω o g j t x : ℂ)
def crossed (ω : Op V →ₗ[ℝ] ℝ) (x y : V) := ω (atSite x elZ * atSite y locZ)
def spinDrive (ω : Op V →ₗ[ℝ] ℝ) (g u : ℝ) (j y : V) := g * zz ω y j - (((2:ℕ):ℝ)*u) * crossed ω y j
def patchLoss (ω : Op V →ₗ[ℝ] ℝ) (o : V → ℕ) (g : ℝ) (j : V) := patchNorm ω o g j false + patchNorm ω o g j true
def Response (ω : Op V →ₗ[ℝ] ℝ) (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u d m k : ℝ) : Prop :=
  ∀ i j, |crossed ω i j + leading J η (spinDrive ω g u j) d i| ≤
    lossR J d m k i + patchLoss ω o g j * kernelNorm J d i
theorem response_ground (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u d : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hb : bipartite J η)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) (hd : 0 < d) (ω : Op V →ₗ[ℝ] ℝ) (hw : Ground (H o J g u) ω) :
    Response ω o J η g u d (3*g/4+u/2) (g+u/4) := by sorry
def oneBody (J : V → V → ℝ) : Matrix V V ℝ := Matrix.of fun i j => -J i j
namespace Flow
variable {I : Type} [Fintype I]
def size (x : I → ℝ) := Real.sqrt (∑ i, x i ^ 2)
def damp (e y : V → ℝ) (v : ℝ) := fun j => Real.exp (-(v * e j)) * y j
def band (e y : V → ℝ) := fun j => fermi 0 (-(e j)) * y j
def hi (d : ℝ) (e y : V → ℝ) := fun j => if d < e j then y j else 0
def cost (b d m : ℝ) (e y : V → ℝ) := size (band e y - hi d e y) + (size (damp e (hi d e y) b) +
    m * ∫ v in (0:ℝ)..b, size (damp e (hi d e y) v))
end Flow
open Kondo.Flow
def Direct (ω : Op V →ₗ[ℝ] ℝ) (J : V → V → ℝ) (η : V → ℝ) (g u d m k : ℝ) (r : V → ℝ) : Prop :=
  (∀ i j, |crossed ω i j| ≤ r i) ∧
  (∀ i, |ω (Q i) - 1/((2:ℕ):ℝ)| ≤ ((2:ℕ):ℝ)*r i ∧ ω (atSite i exchange) = ((3:ℕ):ℝ)*crossed ω i i) ∧
  ∀ i j, |crossed ω i j + g * leading J η (fun y => zz ω y j) d i| ≤
    lossR J d m k i + g * Real.sqrt ((2:ℕ):ℝ) * r j * kernelNorm J d i +
      ((2:ℕ):ℝ)*u * ∑ y, freeK J d y i * r y
def FreeModes (J : V → V → ℝ) (U : Matrix V V ℝ) (e : V → ℝ) : Prop :=
  Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ oneBody J * U = U * diagonal e
def bandLoss (U : Matrix V V ℝ) (e : V → ℝ) (b ρ m : ℝ) (j : V) :=
  max (Flow.cost b ρ m e (U j)) (Flow.cost b ρ m (-e) (U j))
def FreeEstimate (ω : Op V →ₗ[ℝ] ℝ) (J : V → V → ℝ) (η : V → ℝ) (g u d b ρ : ℝ) (U : Matrix V V ℝ) (e : V → ℝ) : Prop :=
  Direct ω J η g u d (((3:ℕ):ℝ)*g/((4:ℕ):ℝ)+u/((2:ℕ):ℝ)) (g+u/((4:ℕ):ℝ)) (bandLoss U e b ρ (((3:ℕ):ℝ)*g/((4:ℕ):ℝ)+u/((2:ℕ):ℝ))) ∧
  ((∀ i, bandLoss U e b ρ (((3:ℕ):ℝ)*g/((4:ℕ):ℝ)+u/((2:ℕ):ℝ)) i ≤ 1/((10000:ℕ):ℝ)) →
    Direct ω J η g u d (g*(((7:ℕ):ℝ)/((16:ℕ):ℝ))+u/((2:ℕ):ℝ)) (g*(((519:ℕ):ℝ)/((1000:ℕ):ℝ))+u/((4:ℕ):ℝ)) (bandLoss U e b ρ (g*(((7:ℕ):ℝ)/((16:ℕ):ℝ))+u/((2:ℕ):ℝ))))
theorem modes_exist (J : V → V → ℝ) (hj : ∀ i j, J i j = J j i) :
    ∃ U e, FreeModes J U e := by sorry
theorem direct_ground (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u d b ρ : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j) (hg : 0 < g) (hu : 0 ≤ u) (hd : 0 < d) (hb : 0 ≤ b)
    (U : Matrix V V ℝ) (e : V → ℝ) (hE : FreeModes J U e) (ω : Op V →ₗ[ℝ] ℝ) (hw : Ground (H o J g u) ω) :
    FreeEstimate ω J η g u d b ρ U e := by sorry
def spinPair (i j : V) : Op V := atSite i locZ * atSite j locZ +
  (1/((2:ℕ):ℝ):ℝ) • (atSite i raiseS * atSite j raiseSᵀ + atSite i raiseSᵀ * atSite j raiseS)
def pairWeight (K : V → V → ℝ) (η : V → ℝ) (i j : V) := -(η i * η j * K j i) / ((2:ℕ):ℝ)
def rkky (K : V → V → ℝ) (η : V → ℝ) : Op V := ∑ i, ∑ j, pairWeight K η i j • spinPair i j
def incidence (K : V → V → ℝ) (η : V → ℝ) (j : V) := (∑ i, |pairWeight K η i j|) + ∑ i, |pairWeight K η j i|
def minEnergy (A : Op V) := sInf {x : ℝ | ∃ ω, State ω ∧ ω A = x}
def moveCost (J K : V → V → ℝ) (d : ℝ) (i : V) := ∑ j, |K j i - freeK J d j i|
def slopeLoss (J K : V → V → ℝ) (s u d m k : ℝ) (r : V → ℝ) (i : V) :=
  lossR J d m k i + s * Real.sqrt ((2:ℕ):ℝ) * r i * kernelNorm J d i +
    ((2:ℕ):ℝ)*u * (∑ j, freeK J d j i * r j) + (s/((4:ℕ):ℝ)) * moveCost J K d i
def ForceChoice (U : Matrix V V ℝ) (e : V → ℝ) (s u a b ρ m k : ℝ) : Prop :=
  (((3:ℕ):ℝ)*s/((4:ℕ):ℝ)+u/((2:ℕ):ℝ) ≤ m ∧ s+u/((4:ℕ):ℝ)+a ≤ k) ∨
  ((∀ i, bandLoss U e b ρ (((3:ℕ):ℝ)*s/((4:ℕ):ℝ)+u/((2:ℕ):ℝ)) i ≤ 1/((10000:ℕ):ℝ)) ∧
    s*(((7:ℕ):ℝ)/((16:ℕ):ℝ))+u/((2:ℕ):ℝ) ≤ m ∧ s*(((519:ℕ):ℝ)/((1000:ℕ):ℝ))+u/((4:ℕ):ℝ)+a ≤ k)
def PathRate (J K : V → V → ℝ) (η : V → ℝ) (g u : ℝ) (U : Matrix V V ℝ) (e : V → ℝ) (s v : ℝ) : Prop :=
  ∃ a b ρ d m k : ℝ, 0 ≤ b ∧ 0 < d ∧
    (∀ i, g^2 * ((((5:ℕ):ℝ)/((4:ℕ):ℝ)) * incidence K η i) ≤ a) ∧
    ForceChoice U e s u a b ρ m k ∧
    ((3:ℕ):ℝ) * (∑ i, slopeLoss J K s u d m k (bandLoss U e b ρ m) i) ≤ v
def RateBound (J K : V → V → ℝ) (η : V → ℝ) (g u : ℝ) (U : Matrix V V ℝ) (e : V → ℝ) (p : ℝ → ℝ) : Prop :=
  Continuous p ∧ ∀ s ∈ Set.Icc 0 g, ∃ v, HasDerivAt p v s ∧ PathRate J K η g u U e s v
def fieldCost (K : V → V → ℝ) (η : V → ℝ) (g : ℝ) :=
  sSup (insert (0:ℝ) (Set.range fun i => g^2 * ((((5:ℕ):ℝ)/((4:ℕ):ℝ)) * incidence K η i)))
def slopeTotal (J K : V → V → ℝ) (s u d m k : ℝ) (r : V → ℝ) := ((3:ℕ):ℝ) * ∑ i, slopeLoss J K s u d m k r i
def basicRate (J K : V → V → ℝ) (η : V → ℝ) (g u b ρ d : ℝ) (U : Matrix V V ℝ) (e : V → ℝ) :=
  slopeTotal J K (g/((2:ℕ):ℝ)) u d (((3:ℕ):ℝ)*g/((4:ℕ):ℝ)+u/((2:ℕ):ℝ)) (g+u/((4:ℕ):ℝ)+fieldCost K η g)
    (bandLoss U e b ρ (((3:ℕ):ℝ)*g/((4:ℕ):ℝ)+u/((2:ℕ):ℝ)))
theorem rkky_shift (o : V → ℕ) (J K : V → V → ℝ) (η : V → ℝ)
    (g u : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hg : 0 < g) (hu : 0 ≤ u) (U : Matrix V V ℝ) (e : V → ℝ) (hE : FreeModes J U e)
    (p : ℝ → ℝ) (hr : RateBound J K η g u U e p) (r : ℝ) (ht : r ∈ Set.Icc 0 (g^2)) :
    |minEnergy (H o J g u + (r-g^2) • rkky K η) -
      (minEnergy (H o J 0 u) + r * minEnergy (rkky K η))| ≤ p g - p 0 := by sorry
theorem rkky_near (o : V → ℕ) (J K : V → V → ℝ) (η : V → ℝ)
    (g u : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hg : 0 < g) (hu : 0 ≤ u) (U : Matrix V V ℝ) (e : V → ℝ) (hE : FreeModes J U e)
    (p : ℝ → ℝ) (hr : RateBound J K η g u U e p) (ω : Op V →ₗ[ℝ] ℝ) (hw : State ω) (q : ℝ)
    (hq : ω (H o J g u) ≤ minEnergy (H o J g u) + q) :
    g^2 * (ω (rkky K η) - minEnergy (rkky K η)) ≤ 2 * (p g - p 0) + q := by sorry
theorem rkky_ground (o : V → ℕ) (J K : V → V → ℝ) (η : V → ℝ)
    (g u : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) (U : Matrix V V ℝ) (e : V → ℝ) (hE : FreeModes J U e)
    (p : ℝ → ℝ) (hr : RateBound J K η g u U e p) (ω : Op V →ₗ[ℝ] ℝ) (hw : Ground (H o J g u) ω) :
    0 ≤ ω (rkky K η) - minEnergy (rkky K η) ∧
    ω (rkky K η) - minEnergy (rkky K η) ≤ 2 * (p g - p 0) / g^2 := by sorry
theorem rkky_comparison (o : V → ℕ) (J K : V → V → ℝ) (η : V → ℝ)
    (g u b ρ d : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) (hb : 0 ≤ b) (hd : 0 < d) (U : Matrix V V ℝ) (e : V → ℝ) (hE : FreeModes J U e)
    (ω : Op V →ₗ[ℝ] ℝ) (hw : Ground (H o J g u) ω) :
    |minEnergy (H o J g u) - (minEnergy (H o J 0 u) + g^2 * minEnergy (rkky K η))| ≤
      g * basicRate J K η g u b ρ d U e ∧
    0 ≤ ω (rkky K η) - minEnergy (rkky K η) ∧
    ω (rkky K η) - minEnergy (rkky K η) ≤ 2 * basicRate J K η g u b ρ d U e / g := by sorry
def net (x : Config V) : ℝ := ∑ i, charge (x i) (x i)
def chargeZero (V : Type) [Fintype V] : Op V := diagonal fun x => if net x = 0 then 1 else 0
def selectQ (V : Type) [Fintype V] (canonical : Bool) : Op V := if canonical then chargeZero V else 1
def heat (A : Op V) (T : ℝ) := NormedSpace.exp ((-1/T) • A)
def partitionQ (A : Op V) (T : ℝ) (canonical : Bool) := Matrix.trace (heat A T * selectQ V canonical)
def gibbs (A : Op V) (T : ℝ) (canonical : Bool) : Op V →ₗ[ℝ] ℝ where
  toFun X := Matrix.trace (heat A T * (selectQ V canonical * X * selectQ V canonical)) /
    partitionQ A T canonical
  map_add' X Y := by simp only [mul_add,add_mul,Matrix.trace_add,add_div]
  map_smul' t X := by simp only [mul_smul_comm,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,
    RingHom.id_apply,mul_div_assoc]
theorem gibbs_bound (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ)
    (g u T : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) (ht : 0 < T) (canonical : Bool) :
    0 < partitionQ (H o J g u) T canonical ∧
    State (gibbs (H o J g u) T canonical) ∧
    (canonical = true → Half (gibbs (H o J g u) T canonical)) ∧
    gibbs (H o J g u) T canonical (H o J g u) ≤
      minEnergy (H o J g u) + T * (Fintype.card V * Real.log 8) := by sorry
theorem rkky_thermal (o : V → ℕ) (J K : V → V → ℝ) (η : V → ℝ)
    (g u T : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) (ht : 0 < T) (U : Matrix V V ℝ) (e : V → ℝ) (hE : FreeModes J U e)
    (p : ℝ → ℝ) (hr : RateBound J K η g u U e p) (canonical : Bool) :
    0 ≤ gibbs (H o J g u) T canonical (rkky K η) - minEnergy (rkky K η) ∧
    g^2 * (gibbs (H o J g u) T canonical (rkky K η) - minEnergy (rkky K η)) ≤
      2 * (p g - p 0) + T * (Fintype.card V * Real.log 8) := by sorry
def offMass (K : V → V → ℝ) := ∑ i, ∑ j, if i = j then 0 else K j i
def offMoment (K : V → V → ℝ) (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) :=
  ∑ i, ∑ j, if i = j then 0 else K j i * (η i * η j * zz ω i j)
theorem ground_moment (o : V → ℕ) (J K : V → V → ℝ) (η : V → ℝ)
    (g u : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) (U : Matrix V V ℝ) (e : V → ℝ) (hE : FreeModes J U e)
    (p : ℝ → ℝ) (hr : RateBound J K η g u U e p) (ω : Op V →ₗ[ℝ] ℝ) (hw : Ground (H o J g u) ω) :
    g^2 * (offMass K / 12 - offMoment K η ω) ≤ (4/3) * (p g - p 0) := by sorry
theorem thermal_moment (o : V → ℕ) (J K : V → V → ℝ) (η : V → ℝ)
    (g u T : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) (ht : 0 < T) (U : Matrix V V ℝ) (e : V → ℝ) (hE : FreeModes J U e)
    (p : ℝ → ℝ) (hr : RateBound J K η g u U e p) (canonical : Bool) :
    g^2 * (offMass K / 12 - offMoment K η (gibbs (H o J g u) T canonical)) ≤
      (4/3) * (p g - p 0) + (2/3) * T * (Fintype.card V * Real.log 8) := by sorry
open scoped Matrix.Norms.Operator
def Cap {I : Type} [Fintype I] (A : Matrix I I ℝ) (a : ℝ) := 0 ≤ a ∧ ∀ x, size (A *ᵥ x) ≤ a * size x
namespace Slab
def motion (A X : Op V) (x : ℝ) : Op V := NormedSpace.exp (x • A) * X * NormedSpace.exp ((-x) • A)
def halfLine (A X : Op V) (a : ℝ) := ∫ t in (0:ℝ)..1, motion A X (a*t/((2:ℕ):ℝ))
def splitPair (A C : Op V) (a : ℝ) : Op V :=
  (halfLine A C (-a))ᵀ * halfLine A C (-a) - halfLine A C a * (halfLine A C a)ᵀ
def slab (A : Op V) (o : V → ℕ) (a : ℝ) (i : V) : Op V :=
  (1/((4:ℕ):ℝ)) • (splitPair A (c o i false) a - splitPair A (c o i true) a)
end Slab
def shortSpin (A : Op V) (o : V → ℕ) (g u a : ℝ) (i : V) :=
  (((8:ℕ):ℝ)/(a*g)) • (Slab.slab A o (((2:ℕ):ℝ)*a) i - Slab.slab A o a i +
    (a*u/((4:ℕ):ℝ)) • Slab.slab A o a i)
theorem slab_recovery (o : V → ℕ) (J : V → V → ℝ) (g u a z r : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0)
    (hz : 0 ≤ z) (hw : ∀ i, ∑ j, |J i j| ≤ z) (hg : 0 < g) (hu : 0 ≤ u) (hb : 2*z+(3*g/4+u/2) ≤ r)
    (ha : 0 < a) (hr : 4*a*r ≤ 1) (i : V) :
    (Slab.slab (H o J g u) o a i)ᵀ = Slab.slab (H o J g u) o a i ∧
    Cap (Slab.slab (H o J g u) o a i - atSite i elZ) (a*r/(1-a*r)) ∧
    Cap (shortSpin (H o J g u) o g u a i - atSite i locZ) (a*(80*r^2+4*u*r)/g) := by sorry
def dirichlet (A : Op V) (ω : Op V →ₗ[ℝ] ℝ) (X : Op V) := ω (comm X (comm A X)) / ((2:ℕ):ℝ)
def TimeBound (o : V → ℕ) (J : V → V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) (g a C R : ℝ) := (∀ i j, |crossed ω i j| ≤ C*g) ∧
    (∀ f, dirichlet (H o J g 0) ω (M f) ≤ C*g^2*∑ i, f i^2) ∧
    ∀ i j, |ω (shortSpin (H o J g 0) o g 0 a i * atSite j locZ) - zz ω i j| ≤ R*a
theorem honey_time (L : ℕ) (g a : ℝ) (hg : 0 < g) (hg' : g ≤ 1) (hv : 1 ≤ ((L:ℝ)+3)*g) (ha : 0 < a) (hx : a ≤ 1/512)
    (ω : Op (Honey L) →ₗ[ℝ] ℝ) (hw : Ground (H (ordering _) (honeyJ L) g 0) ω) :
    TimeBound (ordering _) (honeyJ L) ω g a 1260 605250 := by sorry
theorem cube_frequencies (m : ℕ) (s : ℝ) (hs : 0 < s) (x : Cube m) :
    qSq (cubeJ m) x s ≤ 4/3 ∧ kernelNorm (cubeJ m) s x ≤ 7/6 := by sorry
theorem cube_time (m : ℕ) (g a : ℝ) (hg : 0 < g) (hg' : g ≤ 1) (ha : 0 < a) (hx : a ≤ 1/512)
    (ω : Op (Cube m) →ₗ[ℝ] ℝ) (hw : Ground (H (ordering _) (cubeJ m) g 0) ω) :
    TimeBound (ordering _) (cubeJ m) ω g a (49/6) 4370 := by sorry
theorem cube_grand_time (m : ℕ) (g T a : ℝ) (hg : 0 < g) (hg' : g ≤ 1)
    (ht : 0 < T) (htd : T ≤ g/2) (ha : 0 < a) (hx : a ≤ 1/512) :
    TimeBound (ordering _) (cubeJ m) (gibbs (H (ordering _) (cubeJ m) g 0) T false)
      g a (49/6) 4370 := by sorry
theorem honey_grand_time (L : ℕ) (g T a : ℝ) (hg : 0 < g) (hg' : g ≤ 1)
    (hv : 1 ≤ ((L:ℝ)+3)*g) (ht : 0 < T) (htd : T ≤ g/2) (ha : 0 < a) (hx : a ≤ 1/512) :
    TimeBound (ordering _) (honeyJ L) (gibbs (H (ordering _) (honeyJ L) g 0) T false)
      g a 1260 605250 := by sorry
theorem honey_frequencies (L : ℕ) (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) (hv : 4000 ≤ ((L:ℝ)+3)*s) (x : Honey L) :
    let ℓ := Real.log s⁻¹
    qSq (honeyJ L) x s ≤ 0.742 + 0.381*ℓ ∧ kernelNorm (honeyJ L) s x ≤ 0.338 ∧
    tails s (fun v => qSq (honeyJ L) x v / v) ≤
      (0.742*ℓ + 0.381/2*ℓ^2 + 0.7*(0.742+0.381*ℓ) + 1/2)/Real.pi := by sorry
theorem cube_integrals (M : ℕ) (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) (x : Cube M) :
    kernelNorm (cubeJ M) s x ≤ 0.372 ∧
    tails s (fun v => qSq (cubeJ M) x v / v) ≤
      (4/3*(Real.log s⁻¹+7/10)+1/2)/Real.pi := by sorry
theorem band_integral (J : V → V → ℝ) (U : Matrix V V ℝ) (e : V → ℝ) (h : FreeModes J U e) (hj : ∀ i j, J i j = J j i)
    (s P m : ℝ) (hs : 0 < s) (hs' : s ≤ 1) (hp : 0 ≤ P) (hm : 0 ≤ m) (x : V) (hq : qSq J x s ≤ P^2) :
    bandLoss U e s⁻¹ 0 m x ≤ 2*s*P + m*(1+P*Real.log s⁻¹) := by sorry
def exchangeErrorScale (g : ℝ) := g * (Real.log (((20:ℕ):ℝ)/g))^2
def ExchangeControl (o : V → ℕ) (J K : V → V → ℝ) (η : V → ℝ) (g : ℝ) :=
  (∀ r ∈ Set.Icc 0 (g^2), |minEnergy (H o J g 0 + (r-g^2) • rkky K η) -
    (minEnergy (H o J 0 0) + r*minEnergy (rkky K η))| ≤
      0.02664 * Fintype.card V * g^2 * exchangeErrorScale g) ∧
  (∀ ω, Ground (H o J g 0) ω →
    ω (rkky K η) - minEnergy (rkky K η) ≤ 0.05328 * Fintype.card V * exchangeErrorScale g ∧
    offMass K / ((12:ℕ):ℝ) - offMoment K η ω ≤ 0.03552 * Fintype.card V * exchangeErrorScale g) ∧
  ∀ T : ℝ, 0 < T → ∀ c : Bool,
    gibbs (H o J g 0) T c (rkky K η) - minEnergy (rkky K η) ≤
      Fintype.card V * (0.05328*exchangeErrorScale g + T/g^2 * Real.log ((8:ℕ):ℝ))
theorem exchange_error_limit : Tendsto exchangeErrorScale (𝓝[>] 0) (𝓝 0) := by sorry
theorem honey_rkky (L : ℕ) (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22) (hv : 80000 ≤ ((L:ℝ)+3)*g) :
    ExchangeControl (ordering _) (honeyJ L) (freeK (honeyJ L) (g/20)) honeyColor g := by sorry
theorem cube_rkky (M : ℕ) (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22) :
    ExchangeControl (ordering _) (cubeJ M) (freeK (cubeJ M) (g/20)) cubeColor g := by sorry
def PointwiseExchange (ω : Op V →ₗ[ℝ] ℝ) (J : V → V → ℝ) (η : V → ℝ) (g : ℝ) :=
  ∀ i j, |crossed ω i j + g*leading J η (fun y => zz ω y j) (g/((20:ℕ):ℝ)) i| ≤
    0.02606*g*exchangeErrorScale g
def MixedLaw (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g C D : ℝ) (ω : Op V →ₗ[ℝ] ℝ) :=
  PointwiseExchange ω J η g ∧ (∀ i j, |crossed ω i j| ≤ C*g) ∧
  (∀ f, dirichlet (H o J g 0) ω (M f) ≤ C*g^2*∑ i, f i^2) ∧
  ∀ a : ℝ, 0 ≤ a → a ≤ 1/((256:ℕ):ℝ) → ∀ i j,
    |ω (Slab.slab (H o J g 0) o a i * atSite j locZ) -
      (crossed ω i j + (a*g/((8:ℕ):ℝ))*zz ω i j)| ≤ D*g*a^2
def MixedBox (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g C D : ℝ) :=
  (∀ ω, Ground (H o J g 0) ω → MixedLaw o J η g C D ω) ∧
  ∀ T : ℝ, 0 < T → T ≤ g/((40:ℕ):ℝ) →
    MixedLaw o J η g C D (gibbs (H o J g 0) T false)
theorem honey_response (L : ℕ) (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22) (hv : 80000 ≤ ((L:ℝ)+3)*g) :
    MixedBox (ordering _) (honeyJ L) honeyColor g 0.085 5.83 := by sorry
theorem cube_response (M : ℕ) (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22) :
    MixedBox (ordering _) (cubeJ M) cubeColor g 0.094 11.6 := by sorry
theorem mirror_kernel {V : Type} [Fintype V] {W : Type} [Fintype W] (J : V → V → ℝ)
    (l r : W → V) (η : W → ℝ) (d : ℝ) (hd : 0 < d) (h : Function.Bijective (Sum.elim l r))
    (hj : ∀ i j, J i j = J j i) (he : ∀ i j, J (l i) (l j)*η j = -η i * J (r i) (r j))
    (hm : ∀ i j, i ≠ j → J (l i) (r j) = 0) (hc : ∀ i, 0 ≤ η i * J (l i) (r i)) (hsign : ∀ i, η i * η i = 1) :
    (Matrix.of fun i j => freeK J d (l i) (r j)).PosSemidef := by sorry
def bentSpin (K : V → V → ℝ) (η f : V → ℝ) : Op V := rkky K η + ∑ i, ∑ j, (K i j*(f j-f i)) •
    (η i • atSite i locZ - (f i/((2:ℕ):ℝ)) • (1 : Op V))
theorem mirror_energy {V : Type} [Fintype V] {W : Type} [Fintype W] (K : V → V → ℝ) (η f a b : V → ℝ)
    (l r : W → V) (h : Function.Bijective (Sum.elim l r))
    (hs : ∀ i j, K i j = K j i) (hi : ∀ i j, K (r i) (r j) = K (l i) (l j))
    (hk : (Matrix.of fun i j => K (l i) (r j)).PosSemidef) (he : ∀ i, η (r i) = -η (l i))
    (ha : ∀ i, a (l i) = f (l i) ∧ a (r i) = f (l i)) (hb : ∀ i, b (l i) = f (r i) ∧ b (r i) = f (r i)) :
    minEnergy (bentSpin K η a) + minEnergy (bentSpin K η b) ≤ 2*minEnergy (bentSpin K η f) := by sorry
theorem mirror_rkky {V W : Type} [Fintype V] [Fintype W] (J : V → V → ℝ)
    (η f a b : V → ℝ) (d : ℝ) (l r : W → V) (σ : W → ℝ) (h : Function.Bijective (Sum.elim l r))
    (hd : 0 < d) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hs : ∀ i, σ i * σ i = 1) (hi : ∀ i j, J (r i) (r j) = J (l i) (l j) * (σ i * σ j))
    (hm : ∀ i j, i ≠ j → J (l i) (r j) = 0) (hc : ∀ i, 0 ≤ η (l i) * σ i * J (l i) (r i))
    (he : ∀ i, η (r i) = -η (l i)) (ha : ∀ i, a (l i) = f (l i) ∧ a (r i) = f (l i))
    (hb : ∀ i, b (l i) = f (r i) ∧ b (r i) = f (r i)) :
    let K := freeK J d
    (Matrix.of fun i j => K (l i) (r j)).PosSemidef ∧
      minEnergy (bentSpin K η a) + minEnergy (bentSpin K η b) ≤
        2*minEnergy (bentSpin K η f) := by sorry
theorem cube_gaussian (m : ℕ) (d : ℝ) (hd : 0 < d) (f : Cube m → ℝ) :
    let K := freeK (cubeJ m) d
    minEnergy (rkky K cubeColor) ≤ minEnergy (bentSpin K cubeColor f) := by sorry
def Isotropic (ω : Op V →ₗ[ℝ] ℝ) := ∀ X, ω (comm (total V plus) X) = 0
namespace Readout
open Real
variable {T : Type} [Fintype T]
def fee (K : V → V → ℝ) (f : V → ℝ) := ∑ i, ∑ j, K i j * (f i-f j) * (f i/((2:ℕ):ℝ))
def spread (F : T → V → ℝ) (η : V → ℝ) (i j : V) := ∑ k, (F k i*η i-F k j*η j)^2
def damage (F : T → V → ℝ) (K : V → V → ℝ) (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) :=
  ∑ i, ∑ j, K i j * (η i*η j*zz ω i j) * (1-exp (-spread F η i j/((8:ℕ):ℝ)))
def output (η : V → ℝ) (F G : T → V → ℝ) (i : V) : Op V := ∑ k, G k i • M (fun j => F k j*η j)
def gain (K : V → V → ℝ) (η : V → ℝ) (F G : T → V → ℝ) : Op V := ∑ i, ∑ j, K i j • ((output η F G i-output η F G j) *
    (η i • atSite i locZ - (1/((2:ℕ):ℝ):ℝ) • output η F G i))
end Readout
theorem cube_measurement {T : Type} [Fintype T] (m : ℕ) (d : ℝ) (hd : 0 < d)
    (ω : Op (Cube m) →ₗ[ℝ] ℝ) (hw : State ω) (hi : Isotropic ω) (F G : T → Cube m → ℝ) :
    let K := freeK (cubeJ m) d
    ω (Readout.gain K cubeColor F G) ≤ ω (rkky K cubeColor) - minEnergy (rkky K cubeColor) +
      Readout.damage F K cubeColor ω + ∑ k, Readout.fee K (G k) := by sorry
theorem cube_readout {D : Type} [Fintype D] (m : ℕ) (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22) (F G : D → Cube m → ℝ) :
    let A := H (ordering _) (cubeJ m) g 0
    let K := freeK (cubeJ m) (g/20)
    let test := fun (ω : Op (Cube m) →ₗ[ℝ] ℝ) =>
      ω (Readout.gain K cubeColor F G) - Readout.damage F K cubeColor ω -
        ∑ k, Readout.fee K (G k)
    (∀ ω, Ground A ω → test ω ≤ 0.05328 * Fintype.card (Cube m) * exchangeErrorScale g) ∧
    ∀ T : ℝ, 0 < T → ∀ c : Bool, test (gibbs A T c) ≤
      Fintype.card (Cube m) * (0.05328*exchangeErrorScale g + T/g^2 * Real.log 8) := by sorry
theorem honey_gaussian (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ f : Honey L → ℝ,
      let K := freeK (honeyJ L) d
      minEnergy (rkky K honeyColor) - ε * Fintype.card (Honey L) ≤
        minEnergy (bentSpin K honeyColor f) := by sorry
theorem honey_readout (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ (D : Type) [Fintype D] (F G : D → Honey L → ℝ),
      let A := H (ordering _) (honeyJ L) g 0
      let K := freeK (honeyJ L) (g/20)
      let test := fun (ω : Op (Honey L) →ₗ[ℝ] ℝ) =>
        ω (Readout.gain K honeyColor F G) - Readout.damage F K honeyColor ω -
          ∑ k, Readout.fee K (G k)
      (∀ ω, Ground A ω → test ω ≤
        Fintype.card (Honey L) * (0.05328*exchangeErrorScale g + ε)) ∧
      ∀ T : ℝ, 0 < T → ∀ c : Bool, test (gibbs A T c) ≤
        Fintype.card (Honey L) * (0.05328*exchangeErrorScale g + ε + T/g^2 * Real.log 8) := by sorry
theorem dimer_lower {V : Type} [Fintype V] (K : V → V → ℝ) (η : V → ℝ) (σ : V → V)
    (hs : ∀ i, η i * η i = 1) (hc : ∀ i, η (σ i) = -η i)
    (hi : Function.Involutive σ) (w : ℝ) (hl : 0 ≤ w) (hu : w ≤ 1/2)
    (hm : w*offMass K ≤ ∑ i, K (σ i) i) (ω : Op V →ₗ[ℝ] ℝ) (hw : State ω) (hr : Isotropic ω) :
    (1+w^2/(1-w))/12 * offMass K - (2/3)*(ω (rkky K η) - minEnergy (rkky K η)) ≤
      offMoment K η ω := by sorry
theorem honey_dimer (L : ℕ) (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22) (hv : 80000 ≤ ((L:ℝ)+3)*g) :
    let K := freeK (honeyJ L) (g/20)
    let N := (Fintype.card (Honey L) : ℝ)
    (∀ i e, 0.0111 ≤ K (honeyStep i e) i) ∧ 0.0333*N ≤ offMass K ∧ offMass K ≤ 0.266*N ∧
    ∀ ω, Ground (H (ordering _) (honeyJ L) g 0) ω →
      offMass K/12 + 0.000037*N ≤ offMoment K honeyColor ω := by sorry
theorem cube_dimer (m : ℕ) (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22) :
    let K := freeK (cubeJ m) (g/20)
    let N := (Fintype.card (Cube m) : ℝ)
    (∀ i e, 0.0067 ≤ K (step i e) i) ∧ 0.0402*N ≤ offMass K ∧ offMass K ≤ 0.321*N ∧
    ∀ ω, Ground (H (ordering _) (cubeJ m) g 0) ω →
      offMass K/12 + 0.000009*N ≤ offMoment K cubeColor ω := by sorry

namespace Readout
def Eigen (K U : V → V → ℝ) (e : V → ℝ) := (∀ k l, (∑ i, U k i * U l i) = if k = l then 1 else 0) ∧
  (∀ i j, (∑ k, U k i * U k j) = if i = j then 1 else 0) ∧
  ∀ k i, (∑ j, K i j * (U k i-U k j)) = e k * U k i
def dir (η v : V → ℝ) := M (fun i => v i * η i)
def mass (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) (v : V → ℝ) := ω (dir η v * dir η v)
def load (K : V → V → ℝ) (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) (v : V → ℝ) :=
  ∑ i, ∑ j, K i j * (η i*η j*zz ω i j) * (v i*η i-v j*η j)^2
def price (c y x r : ℝ) := Real.sqrt y * Real.sqrt c * (x+((2:ℕ):ℝ)*x^2) *
  (1/((2:ℕ):ℝ) + r/(((8:ℕ):ℝ)*c))
def surplus (y m r : ℝ) := (max 0 (y*m-Real.sqrt (y*r)/((2:ℕ):ℝ)))^2/(((2:ℕ):ℝ)*y*m)
def Modal (K : V → V → ℝ) (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) (δ : ℝ) : Prop := (∃ U e, Eigen K U e) ∧ ∀ U e, Eigen K U e →
    let N := (Fintype.card V : ℝ)
    let D := offMass K/N
    let B := offMoment K η ω
    let s := fun k => mass η ω (U k)
    let r := fun k => load K η ω (U k)
    (∀ k, 0 ≤ e k ∧ 0 ≤ s k ∧ 0 ≤ r k ∧ r k ≤ ((4:ℕ):ℝ)*(B/N)) ∧
    (∑ k, s k) = N/((4:ℕ):ℝ) ∧ (∑ k, (D-e k)*s k) = B ∧ (∑ k, r k) = ((2:ℕ):ℝ)*B ∧
    (∑ k, surplus (e k) (s k) (r k)) ≤ δ ∧
    ∀ w c : V → ℝ, (∀ k, 0 ≤ w k ∧ w k ≤ e k/((2:ℕ):ℝ)) → (∀ k, 0 < c k) →
      ∑ k, w k * s k ≤ δ + ∑ k, price (c k) (e k) (w k/e k) (r k)

end Readout
theorem honey_modes (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ ω, Ground (H (ordering _) (honeyJ L) g 0) ω →
      Readout.Modal (freeK (honeyJ L) (g/20)) honeyColor ω
        (Fintype.card (Honey L) * (0.05328 * exchangeErrorScale g + ε)) := by sorry
theorem cube_modes (m : ℕ) (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22) :
    ∀ ω, Ground (H (ordering _) (cubeJ m) g 0) ω →
      Readout.Modal (freeK (cubeJ m) (g/20)) cubeColor ω
        (0.05328 * Fintype.card (Cube m) * exchangeErrorScale g) := by sorry

namespace Clifford
def source (f k : V → ℝ) := M f + ∑ i, k i • atSite i elZ
def field (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (f k : V → ℝ) := H o J g u + source f k
def partitionF (o : V → ℕ) (J : V → V → ℝ) (g u t : ℝ) (f k : V → ℝ) := trace (heat (t • field o J g u f k) 1)

variable {W : Type}
def copy (l r : W → V) (f a b : V → ℝ) : Prop :=
  a ∘ l = f ∘ l ∧ -(a ∘ r) = f ∘ l ∧ b ∘ l = -(f ∘ r) ∧ -(b ∘ r) = -(f ∘ r)

end Clifford
theorem physical_wall {V W : Type} [Fintype V] [Fintype W] (o : V → ℕ)
    (J : V → V → ℝ) (η : V → ℝ) (l r : W → V) (σ : W → ℝ) (g u β : ℝ) (f k a b p q : V → ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (h : Function.Bijective (Sum.elim l r)) (hs : ∀ i, σ i*σ i = 1)
    (hi : ∀ i j, J (r i) (r j) = J (l i) (l j) * (σ i*σ j)) (hm : ∀ i j, i ≠ j → J (l i) (r j) = 0)
    (hc : ∀ i, 0 ≤ η (l i)*σ i*J (l i) (r i)) (he : ∀ i, η (r i) = -η (l i))
    (hf : Clifford.copy l r f a b) (hk : Clifford.copy l r k p q) (ht : 0 ≤ β) :
    let E := fun x y => minEnergy (Clifford.field o J g u x y)
    let Z := Clifford.partitionF o J g u β
    E a p + E b q ≤ 2*E f k ∧ (Z f k)^2 ≤ Z a p * Z b q := by sorry
theorem slab_wall {V : Type} [Fintype V] (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ)
    (g u a : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η) (ha : 0 < a) :
    let A := H o J g u
    let B := heat ((a/2) • A) 1
    ∃ P : (V → ℝ) → Op V, P 0 = B * B ∧ (∀ f, (P f)ᵀ = P f) ∧
      (∀ v : V → ℝ, HasDerivAt (fun s : ℝ => P (s • v))
        (B * (∑ i, v i • Slab.slab A o a i) * B) 0) ∧
      ∀ (W : Type) [Fintype W] (l r : W → V) (σ : W → ℝ),
        Function.Bijective (Sum.elim l r) → (∀ i, σ i*σ i = 1) →
        (∀ i j, J (r i) (r j) = J (l i) (l j) * (σ i*σ j)) →
        (∀ i j, i ≠ j → J (l i) (r j) = 0) → (∀ i, 0 ≤ η (l i)*σ i*J (l i) (r i)) →
        (∀ i, η (r i) = -η (l i)) → ∀ n : ℕ, n ≠ 0 →
        ∀ (k : W → ℝ) (f b c : V → ℝ),
        (∀ i, f (l i) = b (l i) + k i * (η (l i)*σ i*J (l i) (r i))) →
        (∀ i, f (r i) = c (r i) + k i * (η (l i)*σ i*J (l i) (r i))) →
        (∀ i, b (r i) = -b (l i)) → (∀ i, c (l i) = -c (r i)) →
        trace ((P f)^n)^2 ≤ Real.exp ((n:ℝ)/a^2 * ∑ i, (k i)^2) *
          (trace ((P b)^n) * trace ((P c)^n)) := by sorry
def Slab.gaussian (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u a : ℝ) : Prop := let A := H o J g u
    let B := heat ((a/((2:ℕ):ℝ)) • A) 1
    ∃ P : (V → ℝ) → Op V, P 0 = B * B ∧ (∀ v, (P v)ᵀ = P v) ∧
      (∀ v : V → ℝ, HasDerivAt (fun s : ℝ => P (s • v))
        (B * (∑ i, v i • Slab.slab A o a i) * B) 0) ∧
      ∀ f : V → ℝ,
        let v := fun i => η i * ∑ j, J i j ^ 2 * (f i - f j)
        let q := (∑ i, ∑ j, (J i j * (f i - f j))^2) / (((4:ℕ):ℝ)*a^2)
        (∀ n : ℕ, n ≠ 0 → trace (P v ^ n)^2 ≤ Real.exp (((2:ℕ):ℝ)*(n:ℝ)*q) * trace (P 0 ^ n)^2) ∧
        ∀ ω, State ω → |ω (P v)| ≤ Real.exp (q - a * minEnergy A)
theorem cube_slab (m : ℕ) (o : Cube m → ℕ) (g u a : ℝ) (ho : Function.Injective o) (ha : 0 < a) :
    Slab.gaussian o (cubeJ m) cubeColor g u a := by sorry
def Slab.mixed (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (A : Op V) (ω : Op V →ₗ[ℝ] ℝ) (a : ℝ) : Prop :=
  ∀ (f : V → ℝ) (B : Op V),
    let Y := ∑ i, (η i * ∑ j, J i j ^ 2 * (f i - f j)) • Slab.slab A o a i
    let E := ω (Bᵀ * comm A B)
    0 ≤ E ∧ ω (Y*B)^2 ≤ (1/(((2:ℕ):ℝ)*a)+((48:ℕ):ℝ)*a) *
      ((∑ i, ∑ j, (J i j*(f i-f j))^2)/((2:ℕ):ℝ)) * E
theorem cube_mixed (m : ℕ) (g u a : ℝ) (hg : 0 < g) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1)
    (ha : 0 < a) (hl : a ≤ 1/512) (ω : Op (Cube m) →ₗ[ℝ] ℝ) (hω : Ground (H (ordering _) (cubeJ m) g u) ω) :
    Slab.mixed (ordering _) (cubeJ m) cubeColor (H (ordering _) (cubeJ m) g u) ω a := by sorry
def Slab.fields (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u a ε : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ i, |f i| ≤ 1/((600:ℕ):ℝ)) →
    ∀ ω : Op V →ₗ[ℝ] ℝ, State ω →
    let A := H o J g u
    let Y := ∑ i, (η i * ∑ j, J i j ^ 2 * (f i - f j)) • Slab.slab A o a i
    ω Y ≤ (1/(((4:ℕ):ℝ)*a^2)+((48:ℕ):ℝ)) * (∑ i, ∑ j, (J i j*(f i-f j))^2) +
      a*(ω A - minEnergy A) + ε * Fintype.card V
theorem honey_fields (g u a ε : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1)
    (ha : 0 < a) (hl : a ≤ 1/256) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ o : Honey n → ℕ, Function.Injective o →
      Slab.fields o (honeyJ n) honeyColor g u a ε := by sorry
def Slab.edgesBound (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u a ε : ℝ) : Prop :=
  ∀ f : V × V → ℝ, (∀ i j, f (i,j) = -f (j,i)) → (∀ i, |f i| ≤ 1/((300:ℕ):ℝ)) →
    ∀ ω : Op V →ₗ[ℝ] ℝ, State ω →
    let A := H o J g u
    let Y := ∑ i, (η i * ∑ j, J i j ^ 2 * f (i,j)) • Slab.slab A o a i
    ω Y ≤ (1/(((4:ℕ):ℝ)*a^2)+((48:ℕ):ℝ)) * (∑ i, ∑ j, (J i j*f (i,j))^2) +
      a*(ω A - minEnergy A) + ε * Fintype.card V
theorem honey_edges (g u a ε : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1)
    (ha : 0 < a) (hl : a ≤ 1/256) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ o : Honey n → ℕ, Function.Injective o →
      Slab.edgesBound o (honeyJ n) honeyColor g u a ε := by sorry
def Slab.localMixed (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (A : Op V) (a k ε : ℝ) (ω : Op V →ₗ[ℝ] ℝ) : Prop :=
  ∀ (U : Finset V) (F : V × V → ℝ) (f : V → ℝ),
    let v := fun i => η i * ∑ j, J i j ^ 2 * F (i,j)
    let Y := ∑ i, v i • Slab.slab A o a i
    (U.card:ℝ) ≤ k → (∀ i j, F (i,j) = -F (j,i)) → (∀ x, |F x| ≤ k) →
    (∀ x, F x ≠ 0 → x.1 ∈ U) → (∑ i, |v i|) ≤ k → (∀ i ∉ U, f i = 0) → (∑ i, |f i|) ≤ k →
    ω (Y*M f)^2 ≤ (1/(((4:ℕ):ℝ)*a^2)+((48:ℕ):ℝ)) *
      (∑ i, ∑ j, (J i j*F (i,j))^2) * (a*dirichlet A ω (M f)) + ε
theorem honey_mixed (g u a k ε : ℝ) (hg : 0 < g) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1)
    (ha : 0 < a) (hl : a ≤ 1/256) (hk : 0 < k) (he : 0 < ε) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ ω, Ground (H (ordering _) (honeyJ L) g u) ω →
      Slab.localMixed (ordering _) (honeyJ L) honeyColor (H (ordering _) (honeyJ L) g u) a k ε ω := by sorry
theorem honey_distance (g : ℝ) (hg : 0 < g) (hg' : g ≤ 1) (W : Bool × ℤ × ℤ → Bool × ℤ × ℤ → ℝ)
    (hW : SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) g 0) W) :
    ∃ b, 0 ≤ b ∧ b ≤ 1/4 ∧ Tendsto (fun R => smear R (honeyCell W) 0) atTop (𝓝 b) ∧
      (∀ i, Tendsto (fun j => honeySign i * honeySign j * W i j) cofinite (𝓝 b)) ∧
      ∀ a : ℝ, 0 < a → a ≤ 1/512 → ∀ R : ℕ, 0 < R →
        0 ≤ smear R (honeyCell W) 0 - b ∧
        smear R (honeyCell W) 0 - b ≤ 8*Real.sqrt (645120/a^3)/R + 1210500*a := by sorry
theorem honey_transfer (g : ℕ → ℝ) (hg : ∀ n, 0 < g n) (hg' : ∀ n, g n ≤ 1) (Y : ℕ → Bool × ℤ × ℤ → Bool × ℤ × ℤ → ℝ)
    (hY : ∀ n, SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) (g n) 0) (Y n))
    (W : Bool × ℤ × ℤ → Bool × ℤ × ℤ → ℝ) (hl : ∀ i j, Tendsto (fun n => Y n i j) atTop (𝓝 (W i j))) :
    ∃ (b : ℝ) (c : ℕ → ℝ), Tendsto c atTop (𝓝 b) ∧
      (∀ n, Tendsto (fun R => smear R (honeyCell (Y n)) 0) atTop (𝓝 (c n))) ∧
      (∀ n i, Tendsto (fun j => honeySign i * honeySign j * Y n i j) cofinite (𝓝 (c n))) ∧
      Tendsto (fun R => smear R (honeyCell W) 0) atTop (𝓝 b) ∧
      ∀ i, Tendsto (fun j => honeySign i * honeySign j * W i j) cofinite (𝓝 b) := by sorry

theorem honey_infrared (g : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^22) (W : Bool × ℤ × ℤ → Bool × ℤ × ℤ → ℝ)
    (hW : SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) g 0) W) :
    ∃ b, 0 ≤ b ∧ b ≤ 1/4 ∧
      (∀ i, Tendsto (fun j => honeySign i * honeySign j * W i j) cofinite (𝓝 b)) ∧
      ∀ (m : ℕ), 1 < m → ∀ a q ε : ℝ, 0 < a → a ≤ 1/256 → 0 < q → 0 < ε →
      ∀ M : ℕ, ∃ L ≥ M,
        let K := freeK (honeyJ L) (g/20)
        let T := (1/3:ℝ) • Matrix.of (honeyJ L)
        let N := (Fintype.card (Honey L) : ℝ)
        let A := (∑ i, ∑ j, K i j)/N
        let D := offMass K/N
        let c := 1/12+0.000037/D
        let joint := fun U e (τ : Honey L → ℝ) => Readout.Eigen K U e ∧ ∀ i, (T^2) *ᵥ U i = τ i • U i
        0.0333 ≤ D ∧ D ≤ A ∧ A ≤ 0.338 ∧ (∃ U e τ, joint U e τ) ∧
        ∀ U e τ, joint U e τ → ∀ r : ℝ, 0 ≤ r →
        (∀ i, max 0 (1-e i/D-e i/D/(2*q)) ≤ (1-e i/A)^2 * τ i^m + r) →
        let cost := fun d : ℝ =>
          (1-Real.sqrt (1-2*(q*min (max 0 (1-d)) (d/(2*q))/d))) * Real.sqrt d / q
        let v := Real.sqrt ((1/(6*a)+32*a)*((A-D)/4+D*c+0.02606*exchangeErrorScale g))
        let R := (Real.sqrt 2*((5/6:ℝ)*(1/Real.sqrt ((m:ℝ)-1)))+(5/12:ℝ)/m)/2
        c-Real.sqrt c*((∑ i, cost (e i/D))/N)-(0.05328*exchangeErrorScale g+ε)/(q*D)-r/4-
          (v*R+2*(0.02606*exchangeErrorScale g+5.83*a^2)+a/32+ε)/A ≤ b := by sorry

theorem honey_kernel (L : ℕ) (d : ℝ) (hd : 0 < d) (ht : d ≤ 1/80000000) (hv : 1000000 ≤ ((L:ℝ)+3)*d) (x : Honey L) :
    let K := freeK (honeyJ L) d
    let A := kernelNorm (honeyJ L) d x
    0.22384 ≤ A ∧ A ≤ 0.2243 ∧ 0.0901 ≤ K x x ∧ K x x ≤ 0.09106 ∧
    0.13278 ≤ A-K x x ∧ A-K x x ≤ 0.1342 ∧
    ∀ j : Fin 3, 0.01949 ≤ K (honeyStep x j) x ∧ K (honeyStep x j) x ≤ 0.01959 := by sorry
theorem honey_dispersion (L : ℕ) (d : ℝ) (hd : 0 < d) (ht : d ≤ 1/80000000) (hv : 1000000 ≤ ((L:ℝ)+3)*d) :
    let K := freeK (honeyJ L) d
    let A := (∑ i, ∑ j, K i j)/(Fintype.card (Honey L):ℝ)
    let D := offMass K/(Fintype.card (Honey L):ℝ)
    let T := (1/3:ℝ) • Matrix.of (honeyJ L)
    let joint := fun U e (τ : Honey L → ℝ) => Readout.Eigen K U e ∧ ∀ i, (T^2) *ᵥ U i = τ i • U i
    (∃ U e τ, joint U e τ) ∧ ∀ U e τ, joint U e τ → ∀ i,
      let z := Real.sqrt (1-τ i)
      let y := e i/D
      0 ≤ τ i ∧ τ i ≤ 1 ∧ 0.435*(1-Real.sqrt (τ i)) ≤ y ∧
      (1/20000 ≤ z → z ≤ 0.008 → 0.689*z ≤ y) ∧
      (1/20000 ≤ z → z ≤ 0.1 → 0.485*z ≤ y) ∧
      (1/20000 ≤ z → z ≤ 0.25 → 0.245*z ≤ y) ∧
      max 0 (1-y-y/(2*0.00225)) ≤ (1-e i/A)^2*τ i^54000+0.000135 := by sorry
theorem honey_price (g : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^22) (W : Bool × ℤ × ℤ → Bool × ℤ × ℤ → ℝ)
    (hW : SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) g 0) W) :
    ∃ b, 0 ≤ b ∧ b ≤ 1/4 ∧
      (∀ i, Tendsto (fun j => honeySign i * honeySign j * W i j) cofinite (𝓝 b)) ∧
      ∀ M : ℕ, ∃ L ≥ M,
        let K := freeK (honeyJ L) (g/20)
        let T := (1/3:ℝ) • Matrix.of (honeyJ L)
        let N := (Fintype.card (Honey L) : ℝ)
        let D := offMass K/N
        let q := (0.00225:ℝ)
        let cost := fun d : ℝ =>
          (1-Real.sqrt (1-2*(q*min (max 0 (1-d)) (d/(2*q))/d))) * Real.sqrt d / q
        let joint := fun U e (τ : Honey L → ℝ) => Readout.Eigen K U e ∧ ∀ i, (T^2) *ᵥ U i = τ i • U i
        (∃ U e τ, joint U e τ) ∧ ∀ U e τ, joint U e τ →
          0.0542-0.2892*((∑ i, cost (e i/D))/N) ≤ b := by sorry
theorem honey_neel (g : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^22) :
    (∃ W, SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) g 0) W) ∧
    ∀ W, SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) g 0) W →
    ∃ b, 0.0026 ≤ b ∧ b ≤ 1/4 ∧
      ∀ i, Tendsto (fun j => honeySign i * honeySign j * W i j) cofinite (𝓝 b) := by sorry
def Slab.thermal (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (A : Op V) (a T : ℝ) : Prop :=
    let ω := gibbs A T false
    ∀ (f : V → ℝ) (B : Op V), Bᵀ = B →
    let Y := ∑ i, (η i * ∑ j, J i j ^ 2 * (f i - f j)) • Slab.slab A o a i
    let E := dirichlet A ω B + ((2:ℕ):ℝ)*T*ω (B^2)
    0 ≤ E ∧ ω (Y*B)^2 ≤ (1/(((2:ℕ):ℝ)*a)+((48:ℕ):ℝ)*a) *
      ((∑ i, ∑ j, (J i j*(f i-f j))^2)/((2:ℕ):ℝ)) * E
theorem cube_thermal_mixed (m n : ℕ) (g u a T : ℝ) (hg : 0 < g) (hu : 0 ≤ u)
    (hb : 3*g/4+u/2 ≤ 1) (ha : 0 < a) (hl : a ≤ 1/512) (hp : (n+1:ℝ)*a*T = 1) :
    Slab.thermal (ordering _) (cubeJ m) cubeColor (H (ordering _) (cubeJ m) g u) a T := by sorry
theorem cube_thermal_sign (m : ℕ) (g u T : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) :
    let A := H (ordering _) (cubeJ m) g u
    partitionQ A T false ≤ (Fintype.card (Cube m) + 1 : ℝ) * partitionQ A T true ∧
    ∀ c i j, 0 ≤ cubeColor i * cubeColor j * zz (gibbs A T c) i j := by sorry
theorem cube_thermal_modes (m : ℕ) (g T : ℝ) (hg : 0 < g) (hg' : g ≤ 1/2^22) (ht : 0 < T) (htg : T ≤ g/40) :
    let K := freeK (cubeJ m) (g/20)
    let ω := gibbs (H (ordering _) (cubeJ m) g 0) T false
    ∀ P e, Readout.Eigen K P e → ∀ f v : Cube m → ℝ,
    let x := fun k => e k * (f k*v k - (f k*v k)^2/2) - T/g^2/2*(f k)^2
    (∀ i, ∑ j, |∑ k, x k * P k i * P k j| ≤ 100) →
    ∑ k, (x k * Readout.mass cubeColor ω (P k) -
      (f k^2/8 * Readout.load K cubeColor ω (P k) + e k * v k^2/2)) ≤
        0.05328*(Fintype.card (Cube m):ℝ)*exchangeErrorScale g := by sorry
theorem cube_exchange_window (d : ℝ) (hd : 0 < d) (hu : d ≤ 1/10^15) :
    ∀ᶠ m : ℕ in Filter.atTop, let K := freeK (cubeJ m) d 0
    let A := ∑ i, K i
    0.113805 ≤ A ∧ A ≤ 0.11384 ∧ 0.054012 ≤ K 0 ∧ K 0 ≤ 0.054037 ∧
    0.059768 ≤ A-K 0 ∧ A-K 0 ≤ 0.059828 ∧ (∀ a, 0.008045526 ≤ K (delta a)) ∧
    ∃ B : Finset (Cube m), B.card = 1024 ∧ 0 ∉ B ∧
      (∀ x ∈ B, ∀ a, ∃ z : ℤ, |z| ≤ 8 ∧ (z : Period m) = x a) ∧
      0.059105652 ≤ ∑ i ∈ B, K i := by sorry
theorem cube_grand_order (g : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^62) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ T : ℝ, 0 < T → T ≤ g^2/160 →
      let ω := gibbs (H (ordering _) (cubeJ m) g 0) T false
      0.0004 ≤ ω (M cubeColor * M cubeColor) / (Fintype.card (Cube m):ℝ)^2 := by sorry
theorem cube_field_response (g : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^62) (h : ℝ) (hh : 0 < h) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ T : ℝ, 0 < T → T ≤ g^2/160 → ∀ c : Bool,
      let A := H (ordering _) (cubeJ m) g 0
      let F := fun B => -T*Real.log (partitionQ B T c)
      0.00012 * h ≤ (F A - F (A - h • M cubeColor)) / (Fintype.card (Cube m):ℝ) := by sorry
def freeBox (g u T h : ℝ) (c : Bool) (m : ℕ) :=
  let B := H (ordering _) (cubeJ m) g u - h • M cubeColor
  (-T)*Real.log (partitionQ B T c)/(Fintype.card (Cube m):ℝ)
def freeBulk (g u T h : ℝ) := Filter.limUnder Filter.atTop (freeBox g u T h true)
def cubeMagnetization (g u T : ℝ) := Filter.limUnder (nhdsWithin (0:ℝ) (Set.Ioi 0))
  (fun h => (freeBulk g u T 0-freeBulk g u T h)/h)
theorem cube_spontaneous (g u T : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) :
    (∀ h c, Tendsto (freeBox g u T h c) atTop (𝓝 (freeBulk g u T h))) ∧
    Tendsto (fun h => (freeBulk g u T 0-freeBulk g u T h)/h)
      (𝓝[>] 0) (𝓝 (cubeMagnetization g u T)) ∧
    cubeMagnetization g u T ∈ Set.Icc (0:ℝ) (1/2) ∧
    (u = 0 → 0 < g → g ≤ 1/2^62 → T ≤ g^2/160 → 0.00012 ≤ cubeMagnetization g u T) := by sorry
def cubeTc (g u : ℝ) := sSup {T : ℝ | 0 < T ∧ 0 < cubeMagnetization g u T}
theorem cube_heat_bound (g u : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) (hc : 3*g/4+u/2 ≤ 1) :
    (∀ T, 512 ≤ T → cubeMagnetization g u T = 0) ∧
    (u = 0 → 0 < g → g ≤ 1/2^62 → cubeTc g u ∈ Set.Icc (g^2/160) 512) := by sorry
namespace Wick
abbrev Point (V : Type) := ℝ × V × Bool
abbrev Leg (V : Type) := Bool × Point V
def orient {D : Type} (p : Bool) (X : Matrix D D ℝ) : Matrix D D ℝ := if p then Xᵀ else X
def timed (o : V → ℕ) (J : V → V → ℝ) (x : Leg V) := Slab.motion (kinetic o J) (orient x.1 (c o x.2.2.1 x.2.2.2)) x.2.1
def Before (x y : Leg V) : Prop := y.2.1 < x.2.1 ∨ (x.2.1 = y.2.1 ∧ (x.1 = true ∨ y.1 = false))
def covariance (o : V → ℕ) (J : V → V → ℝ) (T : ℝ) (x y : Point V) : ℝ :=
  let A := kinetic o J
  let X := Slab.motion A (c o x.2.1 x.2.2) x.1
  let Y := Slab.motion A (c o y.2.1 y.2.2)ᵀ y.1
  if y.1 < x.1 then gibbs A T false (X*Y) else -gibbs A T false (Y*X)
def pairing {I : Type} (F : I → I → ℝ) (x y : Bool × I) : ℝ :=
  if x.1 then (if y.1 then 0 else -F y.2 x.2) else (if y.1 then F x.2 y.2 else 0)
def cut {I E : Type} [AddCommGroup E] [Module ℝ E] (C : I → I → ℝ) (x : I) (A : List I) (f : List I → E) : E :=
  List.rec (motive := fun _ => (List I → E) → E) (fun _ => 0)
    (fun y B ih g => C x y • g B - ih (fun w => g (y::w))) A f
end Wick
theorem free_thermal_wick (o : V → ℕ) (J : V → V → ℝ) (T : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (ht : 0 < T) :
    let C := Wick.covariance o J T
    let F := fun w : List (Wick.Leg V) => gibbs (kinetic o J) T false ((w.map (Wick.timed o J)).prod)
    (∀ U e, FreeModes J U e → ∀ x y, C x y = if x.2.2 = y.2.2 then
      ∑ k, U x.2.1 k * U y.2.1 k * Real.exp ((y.1-x.1) * e k) *
        (if y.1 < x.1 then fermi T (-e k) else -fermi T (e k)) else 0) ∧
    ∀ x (w : List (Wick.Leg V)), (-1:ℝ)^w.length = -1 → (∀ y ∈ w, Wick.Before x y) →
      F (x::w) = Wick.cut (Wick.pairing C) x w F := by sorry
theorem occupation_bound (o : V → ℕ) (J : V → V → ℝ) (T : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (ht : 0 < T) :
    let C := Wick.pairing (fun x y : V × Bool => -gibbs (kinetic o J) T false ((c o y.1 y.2)ᵀ * c o x.1 x.2))
    ∀ (S : Finset (List (Bool × V × Bool))) (k : Bool × V × Bool → List (Bool × V × Bool) → ℝ)
      (G : List (Bool × V × Bool) → ℝ) (r : ℝ), 0 < r →
      (∀ x w, w ∈ S → k x w ≠ 0 → (-1:ℝ)^w.length = -1) →
      (∀ x, 2 + ∑ w ∈ S, |k x w| * (1+r)^w.length ≤ r/2) →
      (∀ A B R, G (A++B++R) = (-1:ℝ)^(A.length*B.length) * G (B++A++R)) →
      (∀ x A, G (x::A) = Wick.cut C x A G + ∑ w ∈ S, k x w * G (w++A)) →
      ∀ w, |G w| ≤ |G []| * r^w.length := by sorry
theorem free_thermal_ordered (o : V → ℕ) (J : V → V → ℝ) (T : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (ht : 0 < T) :
    ∃ G : List (Wick.Leg V) → ℝ, G [] = 1 ∧
      (∀ x w, G (x::w) = Wick.cut (Wick.pairing (Wick.covariance o J T)) x w G) ∧
      (∀ A B R, G (A++B++R) = (-1:ℝ)^(A.length*B.length) * G (B++A++R)) ∧
      ∀ w, (-1:ℝ)^w.length = 1 →
        w.Pairwise (fun x y => Wick.Before x y ∨ (x.2.1 = y.2.1 ∧ x.2.2.1 ≠ y.2.2.1)) →
        gibbs (kinetic o J) T false ((w.map (Wick.timed o J)).prod) = G w := by sorry
theorem cube_thermal_scale (g : ℝ) (hg : 0 < g) (hg' : g ≤ 1) : (∀ T, 2^84*g^2 ≤ T → cubeMagnetization g 0 T = 0) ∧
    (g ≤ 1/2^62 → cubeTc g 0 ∈ Set.Icc (g^2/160) (2^84*g^2)) := by sorry
theorem cube_hubbard_order (g u : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 ≤ u) (hu' : u ≤ g/8) :
    (∀ᶠ m : ℕ in Filter.atTop, ∀ T : ℝ, 0 < T → T ≤ g^2/160 →
      let ω := gibbs (H (ordering _) (cubeJ m) g u) T false
      0.0004 ≤ ω (M cubeColor * M cubeColor) / (Fintype.card (Cube m):ℝ)^2) ∧
    (∀ T : ℝ, 0 < T → T ≤ g^2/160 → 0.00012 ≤ cubeMagnetization g u T) ∧
    cubeTc g u ∈ Set.Icc (g^2/160) 512 := by sorry
theorem thermal_occupation_bound (o : V → ℕ) (J : V → V → ℝ) (T : ℝ) (n : ℕ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (ht : 0 < T) (hn : 0 < n) :
    let I := Bool × (Fin n × V) × Bool
    let p := fun x : (Fin n × V) × Bool => ((x.1.1.val:ℝ)*((1/T)/n), x.1.2, x.2)
    let C := Wick.pairing (fun x y => Wick.covariance o J T (p x) (p y))
    ∀ (S : Finset (List I)) (k : I → List I → ℝ) (G : List I → ℝ) (r : ℝ), 0 < r →
      (∀ x, ∑ w ∈ S, |k x w| * (2+r)^w.length ≤ r/2) →
      (∀ A B R, G (A++B++R) = (-1:ℝ)^(A.length*B.length) * G (B++A++R)) →
      (∀ x A, G (x::A) = Wick.cut C x A G + ∑ w ∈ S, k x w * G (w++A)) →
      ∀ w, |G w| ≤ |G []| * (2+r)^w.length := by sorry
theorem cube_hubbard_scale (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/2^144) :
    Real.sqrt u ≤ 1/2^72 ∧ ∀ g ∈ Set.Icc (Real.sqrt u) ((1:ℝ)/2^72),
      (∀ T : ℝ, 0 < T → T ≤ g^2/160 → 0.00012 ≤ cubeMagnetization g u T) ∧
      (∀ T : ℝ, 2^84*g^2 ≤ T → cubeMagnetization g u T = 0) ∧
      cubeTc g u ∈ Set.Icc (g^2/160) (2^84*g^2) := by sorry
theorem cube_hubbard_window (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2^75) :
    8*u ≤ 1/2^72 ∧ ∀ g ∈ Set.Ioc (0:ℝ) (1/2^72), 8*u ≤ g →
      (∀ T : ℝ, 0 < T → T ≤ g^2/160 → 0.00012 ≤ cubeMagnetization g u T) ∧
      (∀ T : ℝ, 2^59*g^2 ≤ T → cubeMagnetization g u T = 0) ∧
      cubeTc g u ∈ Set.Icc (g^2/160) (2^59*g^2) := by sorry
theorem cube_curie_bound (g u T : ℝ)
    (h : (u = 0 ∧ 0 < g ∧ g ≤ 1/2^62 ∧ 2^51*g^2 ≤ T) ∨
      (0 < g ∧ g ≤ 1/2^72 ∧ 0 ≤ u ∧ u ≤ g/8 ∧ 2^59*g^2 ≤ T)) :
    cubeMagnetization g u T = 0 ∧
    (∀ (m : ℕ) (f : Cube m → ℝ), (∀ i, |f i| ≤ 1) →
      let A := H (ordering _) (cubeJ m) g u
      gibbs A T false (M f*M f) ≤ 1024*(Fintype.card (Cube m):ℝ) ∧
      ∀ b : ℝ, 0 < b → b ≤ 2^23*g*T → ∀ i : Cube m,
        |gibbs (A-b • M f) T false (atSite i locZ)| ≤ 256*b/T) ∧
    (∀ᶠ m : ℕ in Filter.atTop, ∀ (c : Bool) (f : Cube m → ℝ), (∀ i, |f i| ≤ 1) →
      let n := (Fintype.card (Cube m):ℝ)
      let A := H (ordering _) (cubeJ m) g u
      gibbs A T c (M f*M f) ≤ 6*(1024+g/T)*n*(1+Real.log (n+1))) ∧
    ∀ (c : Bool) (f : ∀ m, Cube m → ℝ), (∀ m i, |f m i| ≤ 1) →
      Filter.Tendsto (fun m => gibbs (H (ordering _) (cubeJ m) g u) T c
        (M (f m)*M (f m)) / (Fintype.card (Cube m):ℝ)^2) Filter.atTop (𝓝 0) := by sorry
theorem cube_thermal_sharp (g : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^62) :
    (∀ T : ℝ, 2^51*g^2 ≤ T → cubeMagnetization g 0 T = 0) ∧
    cubeTc g 0 ∈ Set.Icc (g^2/160) (2^51*g^2) := by sorry
end Kondo
