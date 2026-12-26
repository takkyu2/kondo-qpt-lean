module

public import Kondo.Translations

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

/-- R by R cells, containing both honeycomb sites in each cell. -/
def square (R : ℕ) : Finset (ℤ × ℤ) :=
  (range R ×ˢ range R).image (fun p => ((p.1:ℤ),(p.2:ℤ)))

def meanSq (R : ℕ) (f : ℤ × ℤ → ℝ) : ℝ :=
  (∑ x ∈ square R, f x) / (R:ℝ)^2

def smear (R : ℕ) (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : ℝ :=
  meanSq R fun y => meanSq R fun z => f (x + y - z)

namespace Plane

abbrev Pt := ℤ × ℤ
variable {f h : Pt → ℝ} {R : ℕ} {A : ℝ}

theorem coords_inj : Function.Injective (fun p : ℕ × ℕ => ((p.1:ℤ),(p.2:ℤ))) := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp

theorem size (R : ℕ) : #(square R) = R^2 := by
  rw [square,card_image_of_injective _ coords_inj,card_product,card_range,sq]

theorem rect (R : ℕ) (f : Pt → ℝ) :
    ∑ x ∈ square R, f x = ∑ i ∈ range R, ∑ j ∈ range R, f (i,j) := by
  rw [square,sum_image coords_inj.injOn,sum_product]

theorem avg_const (hR : 0 < R) (c : ℝ) : meanSq R (fun _ => c) = c := by
  rw [meanSq,sum_const,nsmul_eq_mul,size,Nat.cast_pow,mul_comm,mul_div_cancel_right₀]
  positivity

theorem avg_sub (R : ℕ) (f h : Pt → ℝ) :
    meanSq R (fun x => f x - h x) = meanSq R f - meanSq R h := by
  rw [meanSq,meanSq,meanSq,sum_sub_distrib,sub_div]

theorem avg_add (R : ℕ) (f h : Pt → ℝ) :
    meanSq R (fun x => f x + h x) = meanSq R f + meanSq R h := by
  rw [meanSq,meanSq,meanSq,sum_add_distrib,add_div]

theorem avg_scale (R : ℕ) (c : ℝ) (f : Pt → ℝ) :
    meanSq R (fun x => c * f x) = c * meanSq R f := by
  rw [meanSq,meanSq,← Finset.mul_sum,mul_div_assoc]

theorem avg_mono (R : ℕ) (he : ∀ x ∈ square R, f x ≤ h x) :
    meanSq R f ≤ meanSq R h := by
  exact div_le_div_of_nonneg_right (sum_le_sum he) (sq_nonneg _)

theorem avg_bound (hR : 0 < R) (he : ∀ x ∈ square R, |f x| ≤ A) :
    |meanSq R f| ≤ A := by
  rw [← avg_const hR A]
  exact (show |meanSq R f| ≤ meanSq R (fun x => |f x|) from by
    rw [meanSq,meanSq,abs_div,abs_of_nonneg (sq_nonneg (R:ℝ))]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans
      (avg_mono _ he)

theorem avg_diff (hR : 0 < R) (he : ∀ x ∈ square R, |f x - h x| ≤ A) :
    |meanSq R f - meanSq R h| ≤ A := by
  rw [← avg_sub]
  exact avg_bound hR he

theorem avg_comm (m n : ℕ) (k : Pt → Pt → ℝ) :
    meanSq m (fun x => meanSq n (k x)) = meanSq n (fun y => meanSq m fun x => k x y) := by
  simp only [meanSq,← Finset.sum_div]
  rw [sum_comm,div_right_comm]

theorem smooth_bound (hR : 0 < R) (he : ∀ x, |f x| ≤ A) (x : Pt) :
    |smear R f x| ≤ A :=
  avg_bound hR fun _ _ => avg_bound hR fun _ _ => he _

theorem smooth_diff (hR : 0 < R) (he : ∀ x, |f x - h x| ≤ A) (x : Pt) :
    |smear R f x - smear R h x| ≤ A :=
  avg_diff hR fun _ _ => avg_diff hR fun _ _ => he _

theorem smooth_const (hR : 0 < R) (c : ℝ) (x : Pt) :
    smear R (fun _ => c) x = c := by
  simp only [smear,avg_const hR]

theorem smooth_change (R : ℕ) (f : Pt → ℝ) (a x : Pt) :
    smear R (fun t => f (t+a)) x = smear R f (x+a) := by
  unfold smear
  congr 1
  funext y
  congr 1
  funext z
  dsimp only
  rw [show x + y - z + a = x + a + y - z by abel]

theorem smooth_comm (m n : ℕ) (f : Pt → ℝ) (x : Pt) :
    smear m (smear n f) x = smear n (smear m f) x := by
  have hx (y z u v : Pt) : x + y - z + u - v = x + u - v + y - z := by abel
  unfold smear
  conv_lhs =>
    enter [2,y]
    rw [avg_comm m n]
  rw [avg_comm m n]
  congr 1
  funext u
  conv_lhs =>
    enter [2,y]
    rw [avg_comm m n]
  rw [avg_comm m n]
  congr 1
  funext v
  congr 1
  funext y
  congr 1
  funext z
  rw [hx]

end Plane

end Kondo
