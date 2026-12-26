module

public import Kondo.WickMode

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I V : Type} [Fintype V] {C : I → I → ℝ}
  {b d r a t : ℝ} {x y : I} {A B W : List I} {G : List I → ℝ}

open Fold

variable {f g : V → ℝ}

def nullBits (V : Type) : Bits V := fun _ => false

theorem stripe_zero (V : Type) [Fintype V] :
    stripe V *ᵥ (Pi.single (nullBits V) (1:ℝ)) = Pi.single (nullBits V) 1 := by
  ext w
  by_cases hw : w = nullBits V
  · subst w
    simp [stripe,mulVec_diagonal,sProd,nullBits,sig]
  simp [stripe,mulVec_diagonal,hw]

theorem field_zero (f : V → ℝ) :
    field f false *ᵥ (Pi.single (nullBits V) (1:ℝ)) = 0 := by
  ext w
  rw [Matrix.mulVec_single_one]
  change field f false w (nullBits V) = 0
  simp only [field,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine sum_eq_zero fun i _ => ?_
  have hn (h : w i = false) : flip i w ≠ nullBits V := by
    intro he
    have := congrFun he i
    simp [nullBits,h] at this
  by_cases h : w i = false
  · simp [mode,h,hn h]
  simp [mode,h]

theorem field_vac (f : V → ℝ) (v : Bits V → ℝ) :
    (field f true *ᵥ v) (nullBits V) = 0 := by
  simp [field,mulVec,dotProduct,Matrix.sum_apply,mode,nullBits]

theorem field_cap (hf : size f ≤ b) (p : Bool) : Cap (field f p) b := by
  have hb := (nonneg f).trans hf
  have he : (field f p)ᵀ * field f p + field f p * (field f p)ᵀ =
      (size f)^2 • (1 : Mat V) := by
    rw [field_tr,← dot_sq]
    cases p
    · rw [add_comm]; exact field_both _ _
    exact field_both _ _
  refine ⟨hb,fun v => ?_⟩
  have hs := congrArg (fun M : Mat V => v ⬝ᵥ M *ᵥ v) he
  simp only [add_mulVec,dotProduct_add,smul_mulVec,one_mulVec,dotProduct_smul,
    smul_eq_mul,dot_sq,← Cap.gram] at hs
  have ht : 0 ≤ v ⬝ᵥ (field f p * (field f p)ᵀ) *ᵥ v := by
    simpa only [Cap.gram,transpose_transpose] using sq_nonneg (size ((field f p)ᵀ *ᵥ v))
  apply le_of_sq_le_sq _ (mul_nonneg hb (nonneg _))
  rw [mul_pow]
  exact le_trans (by linarith only [hs,ht] : _ ≤ (size f)^2 * size v ^ 2) (by
    have := nonneg f; gcongr)

end Wick

end Kondo
