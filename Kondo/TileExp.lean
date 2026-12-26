module

public import Kondo.TileLift

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

open Thermo

variable {V W D : Type} [Fintype V] [Fintype W] [Fintype D] {e : D × V ≃ W}
  {o p : V → ℕ} {J : V → V → ℝ} {η : V → ℝ} {A B : Op V}
  {g u h T : ℝ} {m n l : ℕ}

theorem exp_parts (e : D × V ≃ W) (s : Finset D) (A : Op V) :
    exp (∑ d ∈ s, lift e d A) =
      bundle e (fun i => if i ∈ s then exp A else 1) := by
  induction s using Finset.induction_on with
  | empty => simp [bundle_one]
  | @insert a s ha ih =>
    have hc : Commute (lift e a A) (∑ d ∈ s, lift e d A) := by
      rw [Commute,SemiconjBy,Finset.mul_sum,Finset.sum_mul]
      refine sum_congr rfl fun d _ => ?_
      rw [lift_apply,lift_apply,bundle_mul,bundle_mul]
      congr 1
      funext i
      by_cases h1 : i=a <;> by_cases h2 : i=d <;> simp only [h1,h2,↓reduceIte,mul_one]
      all_goals simp_all
    rw [sum_insert ha]
    rw [Matrix.exp_add_of_commute _ _ hc]
    rw [ih,← lift_exp,lift_apply,bundle_mul]
    congr 1
    funext i
    by_cases he : i=a
    · subst i; simp [ha]
    simp [he]

theorem repeated (e : D × V ≃ W) (A : Op V) (T : ℝ) :
    free (∑ d, lift e d A) T = (Fintype.card D:ℝ)*free A T := by
  have he : heat (∑ d, lift e d A) T = bundle e (fun _ => heat A T) := by
    rw [heat,Finset.smul_sum]
    simp only [← map_smul,exp_parts,mem_univ,↓reduceIte,heat]
  rw [free,free,he,bundle_trace,prod_const,card_univ,Real.log_pow]
  ring

end Tiling

end Kondo
