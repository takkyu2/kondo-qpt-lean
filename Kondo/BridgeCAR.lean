module

public import Kondo.FoldJW

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

open Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

variable {t : W → ℝ} (ht : ∀ i, t i*t i = 1)

theorem step_p (i : W) (s : Bool) :
    allP W * c (ordering W) i s * allP W = -c (ordering W) i s := by
  rw [allP_anticomm,neg_mul,Matrix.mul_assoc,allPP,mul_one]

theorem step_t (i : W) (s : Bool) :
    allP W * (c (ordering W) i s)ᵀ * allP W = -(c (ordering W) i s)ᵀ := by
  simpa only [transpose_mul,allP_t,← Matrix.mul_assoc,transpose_neg] using
    congrArg Matrix.transpose (step_p i s)

theorem turn_ll (i j : W) (s : Bool) (v : Config V → ℝ) :
    turn h ht (((c (priority h) (l i) s)ᵀ * c (priority h) (l j) s) *ᵥ v) =
      ((c (ordering W) i s)ᵀ * c (ordering W) j s) * turn h ht v := by
  rw [← mulVec_mulVec,turn_al,turn_cl]
  simp only [← Matrix.mul_assoc,step_t,neg_mul,neg_neg]

theorem turn_lr (i j : W) (s : Bool) (v : Config V → ℝ) :
    turn h ht (((c (priority h) (l i) s)ᵀ * c (priority h) (r j) s) *ᵥ v) =
      t j • ((c (ordering W) i s)ᵀ * turn h ht v * c (ordering W) j s) := by
  rw [← mulVec_mulVec,turn_al,turn_cr,mul_smul_comm]
  simp only [← Matrix.mul_assoc,step_t,neg_mul,smul_neg,neg_neg]

theorem turn_rl (i j : W) (s : Bool) (v : Config V → ℝ) :
    turn h ht (((c (priority h) (r i) s)ᵀ * c (priority h) (l j) s) *ᵥ v) =
      t i • (c (ordering W) j s * turn h ht v * (c (ordering W) i s)ᵀ) := by
  rw [← mulVec_mulVec,turn_ar,turn_cl]
  simp only [← Matrix.mul_assoc,allPP,one_mul]

theorem turn_rr (i j : W) (s : Bool) (v : Config V → ℝ) :
    turn h ht (((c (priority h) (r i) s)ᵀ * c (priority h) (r j) s) *ᵥ v) =
      (t i*t j) • (turn h ht v * (c (ordering W) j s * (c (ordering W) i s)ᵀ)) := by
  rw [← mulVec_mulVec,turn_ar,turn_cr,mul_smul_comm,smul_mul_assoc,smul_smul]
  simp only [← Matrix.mul_assoc,allPP,one_mul]

end Clifford

end Kondo
