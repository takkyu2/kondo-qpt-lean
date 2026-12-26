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

def c (i : ℕ) := (root (i : ZMod 16)).re

theorem half : root (8:ZMod 16) = -1 := by
  have he : (root (8:ZMod 16))^2 = 1 := by
    rw [sq,← root_add,show (8:ZMod 16)+8=0 by decide,root_zero]
  have hn : root (8:ZMod 16) ≠ 1 := by
    rw [← root_zero (N:=16)]
    exact fun h => (by decide : (8:ZMod 16) ≠ 0) (ZMod.injective_stdAddChar h)
  exact (sq_eq_one_iff.mp he).resolve_left hn

theorem flip (hi : i ≤ 8) : c (8-i) = -c i := by
  rw [c,c,Nat.cast_sub hi,sub_eq_add_neg,root_add,Nat.cast_ofNat,half,root_neg,neg_one_mul,
    Complex.neg_re,Complex.conj_re]

theorem turn (hi : i ≤ 16) : c (16-i) = c i := by
  rw [c,c,Nat.cast_sub hi,ZMod.natCast_self,zero_sub,root_neg,Complex.conj_re]

theorem nonnegative (hi : i ≤ 4) : 0 ≤ c i := by
  let j := (i:ZMod 16)
  have hp : root j = Complex.exp ((↑(2*(Real.pi*j.val/16)):ℂ)*Complex.I) := by
    rw [root,ZMod.stdAddChar_apply,ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  have hj : j.val = i := ZMod.val_natCast_of_lt (by omega)
  change 0 ≤ (root j).re
  rw [hp,Complex.exp_mul_I,hj]
  simp only [Complex.add_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.cos_ofReal_re,Complex.sin_ofReal_im]
  have hh : (i:ℝ) ≤ 4 := by exact_mod_cast hi
  have hc := mul_le_mul_of_nonneg_left hh pi_pos.le
  simpa using cos_nonneg_of_mem_Icc (x:=2*(π*i/16))
    ⟨by linarith [pi_pos,mul_nonneg pi_pos.le (Nat.cast_nonneg (α:=ℝ) i)],by linarith⟩

theorem cosine_square (i : ℕ) : c (i+i) = 2*c i^2 - 1 := by
  have hn := Complex.normSq_eq_norm_sq (root (i:ZMod 16))
  rw [Complex.normSq_apply,root_norm] at hn
  rw [c,c,Nat.cast_add,root_add,Complex.mul_re]
  linarith only [hn]

end Grid

end Kondo
