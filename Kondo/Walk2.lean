module

public import Kondo.Plane

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

namespace Plane

def unitStep (a : Bool) : Pt := if a then (1,0) else (0,1)

def Steps (f : Pt → ℝ) (K : ℝ) : Prop :=
  ∀ a x, |f (x + unitStep a) - f x| ≤ K

def taxicab (x : Pt) : ℝ := |(x.1:ℝ)| + |(x.2:ℝ)|

variable {f : Pt → ℝ} {A : ℝ} {R : ℕ}

theorem Steps.walk (h : Steps f A) (a : Bool) (k : ℤ) (x : Pt) :
    |f (x + k • unitStep a) - f x| ≤ |(k:ℝ)| * A := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_smul,one_smul,← add_assoc]
    apply (abs_sub_le _ (f (x + (n:ℤ) • unitStep a)) _).trans
    apply (add_le_add (h a _) ih).trans
    push_cast
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ n),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)]
    exact le_of_eq (by ring)
  | pred n ih =>
    rw [sub_smul,one_smul,← add_sub_assoc]
    have he := h a (x + (-(n:ℤ)) • unitStep a - unitStep a)
    rw [sub_add_cancel,abs_sub_comm] at he
    apply (abs_sub_le _ (f (x + (-(n:ℤ)) • unitStep a)) _).trans
    apply (add_le_add he ih).trans
    push_cast
    rw [abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ n),
      abs_of_nonpos (show -(n:ℝ) - 1 ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) n])]
    exact le_of_eq (by ring)

theorem Steps.shift (h : Steps f A) (x y : Pt) :
    |f (x + y) - f x| ≤ taxicab y * A := by
  have he : y = y.1 • unitStep true + y.2 • unitStep false := by
    ext <;> simp [unitStep]
  conv_lhs => rw [he,← add_assoc]
  apply (abs_sub_le _ (f (x + y.1 • unitStep true)) _).trans
  exact (add_le_add (h.walk false y.2 _) (h.walk true y.1 x)).trans_eq
    (by unfold taxicab; ring)

theorem axis_sum (h : ∀ x, |f x| ≤ A) (R : ℕ) (a : Bool) :
    |∑ y ∈ square R, (f (y + unitStep a) - f y)| ≤ (R:ℝ) * (2*A) := by
  rw [rect]
  have hb (u v : Pt) : |f u - f v| ≤ 2*A :=
    (abs_sub _ _).trans ((add_le_add (h u) (h v)).trans_eq (two_mul _).symm)
  have hsum (k : ℕ → ℕ → ℝ) (hk : ∀ i, |k i R - k i 0| ≤ 2*A) :
      |∑ i ∈ range R, ∑ j ∈ range R, (k i (j+1) - k i j)| ≤ (R:ℝ)*(2*A) := by
    simp only [sum_range_sub]
    have he := sum_le_sum (s := range R) (fun i _ => hk i)
    rw [sum_const,card_range,nsmul_eq_mul] at he
    exact (abs_sum_le_sum_abs _ _).trans he
  cases a
  · simpa [unitStep] using hsum (fun i j => f (i,j)) (fun _ => hb _ _)
  rw [sum_comm]
  simpa [unitStep] using hsum (fun i j => f (j,i)) (fun _ => hb _ _)

theorem edge_bound (h : ∀ x, |f x| ≤ A) (hR : 0 < R) (a : Bool) :
    |meanSq R (fun y => f (y + unitStep a)) - meanSq R f| ≤ 2*A/R := by
  rw [← avg_sub,meanSq,abs_div,abs_of_nonneg (sq_nonneg (R:ℝ))]
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  apply (div_le_div_of_nonneg_right (axis_sum h R a) (sq_nonneg _)).trans_eq
  field_simp

theorem edge_smooth (h : ∀ x, |f x| ≤ A) (hR : 0 < R) :
    Steps (smear R f) (2*A/R) := by
  intro a x
  unfold smear
  rw [avg_comm,avg_comm R R (fun y z => f (x+y-z))]
  apply avg_diff hR
  intro z _
  have he (y : Pt) : x + unitStep a + y - z = x + (y + unitStep a) - z := by abel
  simp only [he]
  exact edge_bound (f := fun y => f (x+y-z)) (fun _ => h _) hR a

end Plane

end Kondo
