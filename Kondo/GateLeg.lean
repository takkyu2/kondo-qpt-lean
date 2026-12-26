module

public import Kondo.Bare

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Kondo.Flow

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] {J : V → V → ℝ}

namespace Flow

variable (E : Levels (oneBody J))

theorem band_error {C W : Matrix I V ℝ} {ν : I → ℝ} {T m b : ℝ}
    (hc : Bound (mat C) 1) (hw : Bound (mat W) m)
    (he : diagonal ν * C = C * oneBody J + W)
    (ht : 0 ≤ T) (hb : 0 ≤ b) (hbt : 2*b*T ≤ 1) (d : ℝ) (j : V)
    (x : I → ℝ) (hx : ∀ i, x ⬝ᵥ C.col i = 0) :
    |∑ i, x i * C i j * fermi T (ν i)| ≤ Real.sqrt 2 * size x * legLoss E b d m j := by
  have heq (i : I) (k : V) : (W * E.U) i k = (ν i - E.e k) * (C * E.U) i k := by
    have h := congrArg (fun M : Matrix I V ℝ => (M * E.U) i k) he
    simp only [Matrix.add_mul,Matrix.mul_assoc,E.eigen] at h
    rw [← Matrix.mul_assoc C E.U,diagonal_mul,Matrix.add_apply,mul_diagonal] at h
    linarith
  have hn (i : I) (k : V) :
      (-(W * E.U)) i k = ((-ν) i - (-E.e) k) * (C * E.U) i k := by
    rw [Matrix.neg_apply,heq,Pi.neg_apply,Pi.neg_apply]
    ring
  have hC (y : V → ℝ) : size ((C * E.U) *ᵥ y) ≤ size y := by
    simpa only [one_mul] using leg_size E hc y
  have hx' (z : V → ℝ) : x ⬝ᵥ ((C * E.U) *ᵥ z) = 0 := by
    have hz : x ᵥ* C = 0 := funext hx
    rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,hz,zero_dotProduct]
  have h := paired x hx'
    ((band_le heq hC (leg_size E hw) ht hb hbt d (E.U j)).trans
      (le_max_left _ (cost b d m (-E.e) (E.U j))))
    ((band_le hn hC (fun y => (leg_neg _ _).trans (leg_size E hw y)) ht hb hbt d
      (E.U j)).trans (le_max_right _ _))
  rw [row_back,gate_dot] at h
  exact h

end Flow

end Kondo
