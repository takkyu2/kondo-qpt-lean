module

public import Kondo.Eline

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {s : ℝ}

theorem electrons_anti (ho : Function.Injective o) (x y : V) (t : Bool) :
    anti (c o x t)ᵀ (c o y t) = if x=y then 1 else 0 := by
  rw [anti,add_comm,car_mixed o ho]
  simp [eq_comm]

theorem local_right (o : V → ℕ) (j x : V) (t : Bool) {Y : Op V}
    (h : atSite j locZ * Y = Y * atSite j locZ) :
    anti (localLine o j t x)ᵀ Y = anti (c o x t)ᵀ Y * atSite j locZ := by
  rw [localLine,transpose_mul,lift_transpose,z_trans,anti,anti,add_mul,
    mul_assoc,mul_assoc,h,mul_assoc]

theorem local_gram (ho : Function.Injective o) (j x y : V) (t : Bool) :
    anti (localLine o j t x)ᵀ (localLine o j t y) =
      if x=y then (1/4:ℝ) • 1 else 0 := by
  have he : atSite j locZ * localLine o j t y =
      localLine o j t y * atSite j locZ := by
    rw [localLine,mul_assoc,z_c]
  have hh : anti (c o x t)ᵀ (localLine o j t y) =
      atSite j locZ * anti (c o x t)ᵀ (c o y t) := by
    rw [anti,localLine,anti,mul_add,← mul_assoc,← z_ct,mul_assoc,mul_assoc]
  rw [local_right _ _ _ _ he,hh,electrons_anti ho]
  split
  · rw [mul_one,← lift_mul,z_square,lift_smul,lift_one]
  rw [mul_zero,zero_mul]

namespace Levels

variable (L : Levels A) (w : Weights (Config V))

theorem c_iso (ho : Function.Injective o) (t : Bool) :
    (L.cols w (electrons o t))ᴴ * L.cols w (electrons o t) = 1 := by
  ext x y
  rw [L.gram,electrons,electrons,electrons_anti ho,Matrix.one_apply]
  split <;> simp [avg_one]

theorem line_iso (ho : Function.Injective o) (j : V) (t : Bool) :
    (L.cols w (localLine o j t))ᴴ * L.cols w (localLine o j t) =
      (1/4:ℂ) • (1 : Matrix V V ℂ) := by
  ext x y
  rw [L.gram,local_gram ho,Matrix.smul_apply,Matrix.one_apply]
  split <;> simp [avg_one]

theorem line_cross (ho : Function.Injective o) (j : V) (t : Bool) :
    (L.cols w (localLine o j t))ᴴ * L.cols w (electrons o t) =
      (L.avg w (atSite j locZ) : ℂ) • (1 : Matrix V V ℂ) := by
  ext x y
  rw [L.gram,electrons,local_right _ _ _ _ (z_c o j y t),electrons_anti ho,
    Matrix.smul_apply,Matrix.one_apply]
  split <;> simp

theorem line_vertex (ho : Function.Injective o) (j x y : V) (t : Bool) :
    ((L.cols w (localLine o j t))ᴴ * L.cols w (sources o g u t)) x y =
      ((if x=y then L.avg w (atSite y (diagForce g u t) * atSite j locZ) else 0 : ℝ) : ℂ) +
      ((if y=j then (g/2) * L.avg w
        ((c o x t)ᵀ * atSite y (comm locZ (turn t)) * c o y (!t)) else 0 : ℝ) : ℂ) := by
  rw [L.gram,localLine,sources,mixed_vertex ho]
  split_ifs <;> simp

theorem line_R (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hs : 0 < s) (h : Eom A o J g u) (j : V) (t : Bool)
    (hm : L.avg w (atSite j locZ) = 0) :
    (L.cols w (localLine o j t))ᴴ * L.R s * L.cols w (electrons o t) =
      freeR J s * ((L.cols w (localLine o j t))ᴴ * L.cols w (sources o g u t)) * freeR J s +
      freeR J s * (L.cols w (spinSource A o g u j t))ᴴ *
        L.R s * L.cols w (sources o g u t) * freeR J s := by
  rw [L.twice hj hs (L.on_c w hj h t) (L.on_spin w hj h j t),L.line_cross w ho,
    hm,Complex.ofReal_zero,zero_smul,zero_mul,zero_add]

end Levels

end Kondo
