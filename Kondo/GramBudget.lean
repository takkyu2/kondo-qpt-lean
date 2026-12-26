module

public import Kondo.DuoJoint
public import Kondo.PhysLeg

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse



variable {V T : Type} [Fintype V] [Fintype T] {o : T → ℕ}
  {A : Op V} {C : T → Op V} {t k d : ℝ} {i j : T}

theorem schur_sum (D : T → T → ℝ) (hD : ∀ i j, D i j = D j i)
    (hn : ∀ i j, 0 ≤ D i j) (h : ∀ i, ∑ j, D i j ≤ k) (w : T → ℝ) :
    (∑ i, ∑ j, |w i * w j| * D i j) ≤ k * ∑ i, (w i)^2 := by
  have hr (i j : T) : |w i*w j| * D i j ≤
      (w i)^2/2 * D i j + (w j)^2/2 * D j i := by
    rw [abs_mul,hD j i,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hn i j)
    nlinarith only [sq_abs (w i),sq_abs (w j),sq_nonneg (|w i|-|w j|)]
  apply (sum_le_sum fun i _ => sum_le_sum fun j _ => hr i j).trans
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => (w j)^2/2 * D j i),← sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum,← add_mul,add_halves,mul_comm k]
  exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)

theorem label_sum (f : V → ℝ) :
    (∑ i : Label V, f i.1) = 4 * ∑ i, f i := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [Fintype.card_prod]

theorem label_weight (a : ℝ) (w : V → ℝ) :
    (∑ i, (strengths ((a^2)⁻¹ • w) i)^2) = 4 * ((a^2)⁻¹)^2 * ∑ i, (w i)^2 := by
  have he (i : Label V) : (legSign i)^2 = 1 := by
    rw [legSign,mul_pow,sq,sq,Fold.sig_sq,Fold.sig_sq,one_mul]
  simp only [strengths,mul_pow,he,one_mul,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  rw [label_sum (fun i => (w i)^2)]
  ring

end Pulse

end Kondo
