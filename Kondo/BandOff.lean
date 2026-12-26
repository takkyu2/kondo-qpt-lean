module

public import Kondo.ShortMix

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {g u d s m k b T : ℝ} {A : Op V} {ω : Op V →ₗ[ℝ] ℝ}

variable {R D : ℝ}

/-- Only single-electron spectra and explicit positive-frequency tails enter. -/
def BandTest (J : V → V → ℝ) (g u T : ℝ) (U : Matrix V V ℝ) (e : V → ℝ)
    (d b ρ m k R D : ℝ) :=
  FreeModes J U e ∧ 0 < d ∧ T ≤ d/2 ∧ 0 ≤ b ∧ 2*b*T ≤ 1 ∧
  ForceChoice U e g u 0 b ρ m k ∧
  (∀ i, bandLoss U e b ρ m i ≤ R) ∧ (∀ i, legBudget J g u d m k R i ≤ D)

def MixedControl (ω : Op V →ₗ[ℝ] ℝ) (o : V → ℕ) (D : ℝ) :=
  State ω ∧ (∀ j, ω (atSite j locZ) = 0) ∧ ∀ j t i l, |corrLeg ω o j t i l| ≤ D

theorem MixedControl.diag (h : MixedControl ω o D) (i j : V) : |crossed ω i j| ≤ D := by
  have hh (t : Bool) : |occupationSpin ω i j t| ≤ D := by
    rw [← line_product ω o, corr_eq]
    exact h.2.2 j t i i
  have h1 := abs_le.mp (hh false)
  have h2 := abs_le.mp (hh true)
  rw [abs_le]
  constructor <;> linarith [cross_eq ω i j]

theorem MixedControl.slow (h : MixedControl ω o D) (hs : Isotropic ω) (hg : 0 < g)
    (J : V → V → ℝ) (u : ℝ) (f : V → ℝ) :
    dirichlet (H o J g u) ω (M f) ≤ g*D*∑ i, f i^2 := by
  rw [hs.f_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have h0 := (neg_le_abs _).trans (h.diag i i)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0 hg.le) (sq_nonneg _)

theorem band_line (L : Levels (H o J g u)) (E : Levels (oneBody J)) (ρ : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 ≤ T) (hb : 0 ≤ b) (hbt : 2*b*T ≤ 1)
    (hc : ForceChoice E.U E.e g u 0 b ρ m k) :
    LineBound L (L.eqm T) o g u m k := by
  simp only [ForceChoice,Nat.cast_ofNat,add_zero] at hc
  rcases hc with h|⟨he,h1,h2⟩
  · exact (line_norm L T ho hg hu).raise h.1 h.2
  exact (line_upgrade L E ρ ho hj hp hg hu ht hb hbt he).raise h1 h2

variable {U : Matrix V V ℝ} {e : V → ℝ} {ρ : ℝ}

theorem BandTest.control (test : BandTest J g u T U e d b ρ m k R D)
    (L : Levels (H o J g u)) (ho : Function.Injective o)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 ≤ T) :
    MixedControl (L.equilibrium T) o D := by
  obtain ⟨hE,hd,htd,hb,hbt,hc,hr,hD⟩ := test
  let E : Levels (oneBody J) := ⟨U,e,hE.1,hE.2.1,hE.2.2⟩
  have hl := band_line L E ρ ho hj hp hg hu ht hb hbt hc
  refine ⟨L.state T,L.mean_z T (plus_H o J g u),fun j t i l => ?_⟩
  refine (L.off_budget E ho hj hp hd ht htd (H_eom ho) (plus_H o J g u)
    hg hu hb hbt ρ hl hr i l j t).trans ?_
  linarith [hD i,hD l]

theorem BandTest.ground (test : BandTest J g u 0 U e d b ρ m k R D)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) (hw : Ground (H o J g u) ω) :
    MixedControl ω o D := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u hj)
  have hh := test.control L ho hj hp hg.le hu le_rfl
  rwa [L.at_zero (bipartite_finite o J η g u ho hj hp hc hg hu) hw] at hh

theorem BandTest.grand (test : BandTest J g u T U e d b ρ m k R D)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) :
    MixedControl (gibbs (H o J g u) T false) o D := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u hj)
  rw [L.grand_eq ht]
  exact test.control L ho hj hp hg hu ht.le

end Kondo
