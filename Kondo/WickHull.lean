module

public import Kondo.WickFinite

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {D : Type} [Fintype D] {w : D → ℝ} {a : ℝ}

def budget (w : D → ℝ) (a : ℝ) : Set (D → ℝ) := {x | ∑ d, |x d| * w d ≤ a}

theorem budget_convex (hw : ∀ d, 0 ≤ w d) : Convex ℝ (budget w a) := by
  intro x hx y hy t u ht hu h
  change ∑ d, |(t • x + u • y) d| * w d ≤ a
  calc
    _ ≤ ∑ d, (t * |x d| + u * |y d|) * w d := by
      refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_right ?_ (hw d)
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg hu])
    _ = t * (∑ d, |x d| * w d) + u * (∑ d, |y d| * w d) := by
      simp only [add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]
    _ ≤ t*a + u*a := add_le_add (mul_le_mul_of_nonneg_left hx ht)
      (mul_le_mul_of_nonneg_left hy hu)
    _ = a := by rw [← add_mul,h,one_mul]

theorem budget_compact (hw : ∀ d, 0 < w d) : IsCompact (budget w a) := by
  let u := fun d => a / w d
  refine (isCompact_Icc (a := -u) (b := u)).of_isClosed_subset ?_ ?_
  · exact isClosed_le (f := fun x : D → ℝ => ∑ d, |x d| * w d) (by fun_prop) continuous_const
  intro x hx
  have h (i : D) : |x i| ≤ u i := by
    apply (le_div_iff₀ (hw i)).mpr
    exact (single_le_sum (f := fun d => |x d| * w d)
      (fun d _ => mul_nonneg (abs_nonneg _) (hw d).le) (mem_univ i)).trans hx
  exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩

theorem budget_point (hw : ∀ d, 0 < w d) (ha : 0 ≤ a)
    (i : D) (ε : ℝ) (he : |ε| = 1) :
    Pi.single i (ε * (a / w i)) ∈ budget w a := by
  simp only [budget,Set.mem_ofPred_eq,Pi.single_apply]
  rw [sum_eq_single i]
  · rw [ite_eq_left rfl,abs_mul,he,one_mul,abs_of_nonneg (div_nonneg ha (hw i).le),
      div_mul_cancel₀ _ (hw i).ne']
  · intro j _ hj
    simp [hj]
  simp

end Wick

end Kondo
