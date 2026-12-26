module

public import Kondo.GibbsQ
public import Kondo.FreeEntropy

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V] {A B : Op V} {η : V → ℝ} {T : ℝ}

theorem spin_card_log (V : Type) [Fintype V] :
    Real.log (Fintype.card (Config V)) = Fintype.card V * Real.log 8 := by
  change Real.log (Fintype.card (V → Fin 8)) = _
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow]
  norm_num

theorem Levels.entropy (L : Levels A) (h : FiniteLaw A η)
    (hq : totalQ V * A = A * totalQ V) (ht : 0 < T) (c : Bool) :
    gibbs A T c A ≤ minEnergy A + T * (Fintype.card V * Real.log 8) := by
  have he := finite_entropy (L.mass_pos h T c) (L.mass_sum h T c)
    (e := fun i => (L.e i - L.bottom) / T) (L.mass_cap h T c)
  simp only [← mul_div_assoc,mul_sub,← Finset.sum_div,sum_sub_distrib,← Finset.sum_mul,
    L.mass_sum h,one_mul,← L.gibbs_energy hq,spin_card_log] at he
  rw [div_le_iff₀ ht] at he
  rw [L.eq_min,L.avg_energy]
  linarith

theorem gibbs_bound (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ)
    (g u T : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) (ht : 0 < T) (canonical : Bool) :
    0 < partitionQ (H o J g u) T canonical ∧
    State (gibbs (H o J g u) T canonical) ∧
    (canonical = true → Half (gibbs (H o J g u) T canonical)) ∧
    gibbs (H o J g u) T canonical (H o J g u) ≤
      minEnergy (H o J g u) + T * (Fintype.card V * Real.log 8) := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u hj)
  have h := bipartite_finite o J η g u ho hj hp hc hg hu
  refine ⟨(Real.exp_pos _).trans_le (L.part_min h T _),L.gibbs_state h T _,?_,
    L.entropy h (charge_H o J g u) ht _⟩
  rintro rfl
  exact L.gibbs_half h T

end Kondo
