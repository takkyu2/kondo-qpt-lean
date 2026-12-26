module

public import Kondo.MeanLimit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

namespace Plane

variable {f : Pt → ℝ} {R : ℕ} {K : ℝ}

theorem double (R : ℕ) (f : Pt → ℝ) :
    meanSq (R+R) f = meanSq 2 (fun p => meanSq R (fun y => f (R • p + y))) := by
  have h (g : Pt → ℝ) :
      meanSq 2 g = (g (0,0) + g (0,1) + (g (1,0) + g (1,1))) / 4 := by
    rw [meanSq,rect]
    norm_num [sum_range_succ]
  rw [h]
  simp only [meanSq,rect]
  simp only [sum_range_add,sum_add_distrib,Nat.cast_add,Prod.smul_mk,nsmul_eq_mul,
    Prod.mk_add_mk,mul_zero,mul_one,zero_add]
  ring

theorem split_smooth (R : ℕ) (f : Pt → ℝ) (x : Pt) :
    smear (R+R) f x = meanSq 2 fun p => meanSq 2 fun q =>
      smear R f (x + R • (p-q)) := by
  unfold smear
  rw [double]
  congr 1
  funext p
  simp only [double R]
  rw [avg_comm R 2]
  congr 1
  funext q
  congr 1
  funext y
  congr 1
  funext z
  rw [smul_sub]
  congr 1
  abel

theorem small_diff {p q : Pt} (hp : p ∈ square 2) (hq : q ∈ square 2) :
    taxicab (p-q) ≤ 2 := by
  obtain ⟨⟨a,b⟩,hh,rfl⟩ := mem_image.mp hp
  obtain ⟨⟨c,d⟩,hk,rfl⟩ := mem_image.mp hq
  simp only [mem_product,mem_range] at hh hk
  have he (i j : ℕ) (hi : i < 2) (hj : j < 2) : |(i:ℝ) - j| ≤ 1 := by
    interval_cases i <;> interval_cases j <;> norm_num
  simp only [taxicab,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,Int.cast_natCast]
  exact (add_le_add (he a c hh.1 hk.1) (he b d hh.2 hk.2)).trans_eq (by norm_num)

theorem taxicab_smul (R : ℕ) (x : Pt) : taxicab (R • x) = R * taxicab x := by
  simp [taxicab,nsmul_eq_mul,abs_mul,mul_add]

def Control (f : Pt → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ r : ℕ, 0 < r → Steps (smear r f) (K / (r:ℝ)^2)

theorem Control.double_error (h : Control f K) (hR : 0 < R) (x : Pt) :
    |smear (R+R) f x - smear R f x| ≤ 2*K/R := by
  rw [split_smooth]
  have hh : 0 < (2:ℕ) := by decide
  have h' (b : ℝ) : meanSq 2 (fun _ => meanSq 2 (fun _ => b)) = b := by
    simp only [avg_const hh]
  conv_lhs => enter [1,2]; rw [← h' (smear R f x)]
  apply avg_diff hh
  intro p hp
  apply avg_diff hh
  intro q hq
  apply ((h.2 R hR).shift x (R • (p-q))).trans
  rw [taxicab_smul]
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have hk := h.1
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (small_diff hp hq) hr.le)
    (by positivity : 0 ≤ K / (R:ℝ)^2)).trans_eq
  field_simp

end Plane

end Kondo
