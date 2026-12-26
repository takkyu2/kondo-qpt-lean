module

public import Kondo.Confined

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

variable {S R : Finset V} {X : Op V} {r t w z : ℝ}

/-- One commutator before an arbitrary linear continuation. It suffices
to control the continuation on inputs supported on one more site. -/
def LocalCost (o : V → ℕ) (A : Op V) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ (S : Finset V) (X : Op V) (a : ℝ), Confined o S X → Cap X a →
    ∀ (F : Op V →ₗ[ℝ] Op V) (b : ℝ), 0 ≤ b →
      (∀ (R : Finset V) (Y : Op V) (w : ℝ), R.card ≤ S.card + 1 →
        Confined o R Y → Cap Y w → Cap (F Y) (b*w)) →
      Cap (F (comm A X)) (b*(2*r*S.card*a))

namespace LocalCost

theorem mono (ha : LocalCost o A r) (h : r ≤ t) : LocalCost o A t := by
  refine ⟨ha.1.trans h,fun S X a hx hc F b hb hf =>
    (ha.2 S X a hx hc F b hb hf).mono ?_⟩
  have := hc.1
  gcongr

theorem add (ha : LocalCost o A r) (hb : LocalCost o B t) : LocalCost o (A+B) (r+t) := by
  refine ⟨add_nonneg ha.1 hb.1,fun S X a hx hc F b hu hf => ?_⟩
  have he : comm (A+B) X = comm A X + comm B X := by
    simp only [comm,add_mul,mul_add]
    abel
  rw [he,map_add]
  exact ((ha.2 S X a hx hc F b hu hf).add (hb.2 S X a hx hc F b hu hf)).mono
    (le_of_eq (by ring))

theorem site (ho : Function.Injective o) (hg : 0 ≤ g) (hu : 0 ≤ u) :
    LocalCost o (total V (vertex g u)) (3*g/4+u/2) := by
  refine ⟨by positivity,fun S X a hx hc F b hb hf => ?_⟩
  have he : comm (total V (vertex g u)) X =
      ∑ i ∈ S, comm (atSite i (vertex g u)) X := by
    rw [total,comm_sum]
    symm
    apply sum_subset (subset_univ S)
    intro i _ hi
    exact hx.vanish (Inside.site ho (vertex_even _ _) (mem_singleton_self i))
      (disjoint_singleton_right.mpr hi)
  rw [he,map_sum]
  have hl (i : V) (hi : i ∈ S) : Cap (F (comm (atSite i (vertex g u)) X))
      (b*(2*(3*g/4+u/2)*a)) := by
    have hv : Confined o S (atSite i (vertex g u)) :=
      Confined.put (even_graded (vertex_even _ _)) hi
    apply hf S _ _ (by omega) _ ((cap_vertex i hg hu).commutator hc)
    simpa only [union_idempotent] using hv.bracket hx
  refine (Cap.sum S hl).mono ?_
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end LocalCost

end Kondo
