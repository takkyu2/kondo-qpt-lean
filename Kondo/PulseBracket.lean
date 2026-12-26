module

public import Kondo.PulseKron

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology Set NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi

variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype T]

variable {U J : T → Matrix I I ℝ} {L M : Matrix I I ℝ}

theorem bracket (hc : ∀ i j, U i * J j = -(J j * U i))
    (hl : ∀ i, U i*L-L*U i = J i) (hm : ∀ i, U i*M-M*U i = J i) :
    (∑ i, U i ⊗ₖ U i) * (drift L M + ∑ j, J j ⊗ₖ J j) -
    (drift L M + ∑ j, J j ⊗ₖ J j) * (∑ i, U i ⊗ₖ U i) =
    ∑ i, (J i ⊗ₖ U i + U i ⊗ₖ J i) := by
  have he : Commute (∑ i, U i ⊗ₖ U i) (∑ j, J j ⊗ₖ J j) :=
    Commute.sum_left _ _ _ fun i _ =>
      Commute.sum_right _ _ _ fun j _ => twin_comm (hc i j) (hc i j)
  rw [mul_add,add_mul,he.eq,add_sub_add_right_eq_sub,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => twin_drift (hl i) (hm i)

omit [DecidableEq I] in
theorem two (hc : ∀ i j, U i * J j = -(J j * U i))
    (hu : ∀ i j, U i * U j = -(U j * U i)) :
    Commute (∑ i, U i ⊗ₖ U i) (∑ i, (J i ⊗ₖ U i + U i ⊗ₖ J i)) :=
  Commute.sum_left _ _ _ fun i _ =>
    Commute.sum_right _ _ _ fun j _ =>
      (twin_comm (hc i j) (hu i j)).add_right (twin_comm (hu i j) (hc i j))

omit [Fintype I] in
theorem square (U J : T → Matrix I I ℝ) (x : ℝ) (L M : Matrix I I ℝ) :
    drift L M + (∑ j, J j ⊗ₖ J j) - x • (∑ i, (J i ⊗ₖ U i + U i ⊗ₖ J i)) +
      x^2 • (∑ i, U i ⊗ₖ U i) =
    drift L M + (∑ i, (J i - x • U i) ⊗ₖ (J i - x • U i)) := by
  rw [add_sub_assoc,add_assoc,Finset.smul_sum,Finset.smul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  simp_rw [complete]

end Pulse

end Kondo
