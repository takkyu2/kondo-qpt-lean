module

public import Kondo.GridCos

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

def loss (k : ZMod N) (i : ℕ) := 1 - cosN k i

theorem loss_nonneg (k : ZMod N) (i : ℕ) : 0 ≤ loss k i :=
  sub_nonneg.mpr (le_of_abs_le (cosN_abs k i))

theorem cosine_step (k : ZMod N) (i : ℕ) :
    cosN k (i+2) + cosN k i = 2*cosN k (i+1)*cosN k 1 := by
  have hh (j : ZMod N) : (root (j+k)).re + (root (j-k)).re = 2*(root j).re*(root k).re := by
    rw [sub_eq_add_neg,root_add,root_add,root_neg,Complex.mul_re,Complex.mul_re,
      Complex.conj_re,Complex.conj_im]
    ring
  have he := hh (k*↑(i+1:ℕ))
  rw [(show k*↑(i+1:ℕ)+k=k*↑(i+2:ℕ) by push_cast; ring),
    show k*↑(i+1:ℕ)-k=k*(i:ZMod N) by push_cast; ring] at he
  rw [cosN_one]
  exact he

theorem loss_step (k : ZMod N) (i : ℕ) :
    loss k (i+2) - loss k (i+1) = loss k (i+1) - loss k i +
      2 * loss k 1 * (1-loss k (i+1)) := by
  unfold loss
  linarith only [cosine_step k i]

theorem loss_cap (k : ZMod N) (i : ℕ) :
    loss k i ≤ (i:ℝ)^2*loss k 1 ∧
    loss k (i+1) - loss k i ≤ (2*i+1:ℝ)*loss k 1 := by
  induction i with
  | zero => norm_num [loss]
  | succ i ih =>
    push_cast
    constructor
    · linarith only [ih.1,ih.2]
    linarith only [ih.2,loss_step k i,mul_nonneg (loss_nonneg k 1) (loss_nonneg k (i+1))]

end Grid

end Kondo
