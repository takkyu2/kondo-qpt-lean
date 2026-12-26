module

public import Kondo.GridTaylor

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

variable [NeZero N]

def bound (x : ℝ) (i : ℝ) := i^2*x - (i^2*(i^2-1))/6*x^2

theorem lower (k : ZMod N) (i : ℕ) :
    bound (loss k 1) i ≤ loss k i ∧
    bound (loss k 1) (i+1:ℝ) - bound (loss k 1) i ≤ loss k (i+1) - loss k i := by
  induction i with
  | zero => norm_num [bound,loss]
  | succ i ih =>
    have he := mul_le_mul_of_nonneg_left (loss_cap k (i+1)).1 (loss_nonneg k 1)
    push_cast at he ⊢
    constructor
    · linarith only [ih.1,ih.2]
    unfold bound at *
    linarith only [loss_step k i,ih.2,he]

theorem shape_gap {a b c A B C u v w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : u ≤ a) (hv : v ≤ b) (hw : w ≤ c)
    (hA : a ≤ A) (hB : b ≤ B) (hC : c ≤ C) :
    u+v+w - (A*B+A*C+B*C) ≤ 1 - (1-a)*(1-b)*(1-c) := by
  linarith only [hu,hv,hw,mul_le_mul hA hB hb (ha.trans hA),
    mul_le_mul hA hC hc (ha.trans hA),mul_le_mul hB hC hc (hb.trans hB),
    mul_nonneg (mul_nonneg ha hb) hc]

end Grid

end Kondo
