module

public import Kondo.WickGround
public import Kondo.WickClose

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

open Fold

variable {I V : Type} [Fintype V] {C : I → I → ℝ} {b : ℝ}

theorem parity_cap (V : Type) [Fintype V] : Cap (stripe V) 1 := by
  refine ⟨zero_le_one,fun v => ?_⟩
  rw [one_mul]
  apply le_of_sq_le_sq _ (nonneg _)
  rw [Cap.gram,stripe_trans,stripe_sq,one_mulVec,dot_sq]

/-- A real Gram factorization, with different vectors on the two legs.
No positivity of the skew kernel is required. -/
structure Gram (V : Type) [Fintype V] (C : I → I → ℝ) (b : ℝ) where
  left : I → V → ℝ
  right : I → V → ℝ
  pos : 0 ≤ b
  skew : ∀ x y, C y x = -C x y
  eq : ∀ x y, right y ⬝ᵥ left x = C x y
  left_le : ∀ x, size (left x) ≤ b
  right_le : ∀ y, size (right y) ≤ b

theorem vacDecide (V : Type) [Fintype V] :
    (fun i j : Bits V => Classical.propDecidable (i = j)) =
      (inferInstance : DecidableEq (Bits V)) := Subsingleton.elim _ _

/-- Realize the covariance on the vacuum of a copy of the occupation space. -/
def Gram.frame (l : Gram V C b) : Frame (Bits V) C b where
  vac := nullBits V
  P := stripe V
  D y := field (l.right y) false
  B x := field (l.left x) true
  pos := l.pos
  skew := l.skew
  pd y := field_odd _ _
  pb x := by rw [field_odd,neg_neg]
  dd y x := field_same _ _
  db y x := by rw [vacDecide V,← l.eq,← field_both,add_sub_cancel_right]
  p0 := by rw [vacDecide V]; exact stripe_zero V
  d0 _ := by rw [vacDecide V]; exact field_zero _
  b0 _ := field_vac _
  pc := parity_cap V
  dc y := field_cap (l.right_le y) _
  bc x := field_cap (l.left_le x) _

end Wick

end Kondo
