module

public import Kondo.TwoGates

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp

variable {I V : Type} [Fintype I] [Fintype V] {J : V → V → ℝ}

def oneBody (J : V → V → ℝ) : Matrix V V ℝ := Matrix.of fun i j => -J i j

theorem bare_modes (hj : ∀ i j, J i j = J j i) : Nonempty (Levels (oneBody J)) :=
  Levels.exists_of_symm (by ext i j; exact congrArg Neg.neg (hj j i))

namespace Flow

variable (E : Levels (oneBody J))

def legLoss (b d m : ℝ) (j : V) :=
  max (cost b d m E.e (E.U j)) (cost b d m (-E.e) (E.U j))

theorem cost_nn {b m : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ m) (d : ℝ) (e y : V → ℝ) :
    0 ≤ cost b d m e y :=
  add_nonneg (nonneg _) (add_nonneg (nonneg _) (mul_nonneg hm
    (intervalIntegral.integral_nonneg hb (fun _ _ => nonneg _))))

theorem legLoss_nn {b m : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ m) (d : ℝ) (j : V) :
    0 ≤ legLoss E b d m j :=
  (cost_nn hb hm d _ _).trans (le_max_left _ _)

omit [Fintype I] in
theorem row_back (C : Matrix I V ℝ) (j : V) :
    (C * E.U) *ᵥ E.U j = C.col j := by
  ext i
  have h := congrArg (fun M : Matrix I V ℝ => M i j) (show (C * E.U) * E.Uᵀ = C by
    rw [Matrix.mul_assoc,E.right,Matrix.mul_one])
  exact h

theorem leg_size {C : Matrix I V ℝ} {k : ℝ} (h : Bound (mat C) k) (y : V → ℝ) :
    size ((C * E.U) *ᵥ y) ≤ k * size y := by
  rw [← Matrix.mulVec_mulVec]
  exact (applied h _).trans_eq (congrArg (k * ·) (size_iso E.left _))

theorem leg_neg (C : Matrix I V ℝ) (y : V → ℝ) :
    size ((-C) *ᵥ y) ≤ size (C *ᵥ y) := by
  apply contract
  intro i
  simp [Matrix.neg_mulVec]

end Flow

end Kondo
