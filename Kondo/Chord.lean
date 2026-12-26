module

public import Kondo.PhaseZ

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

variable {N : ℕ} [NeZero N]

def halfMark (j : ZMod N) : Bool := decide (2*j.val ≤ N)

def nearZero (j : ZMod N) : ZMod N := if halfMark j then j else -j

def arc (j : ZMod N) := (nearZero j).val

theorem arc_half (j : ZMod N) : 2*(nearZero j).val ≤ N := by
  unfold nearZero halfMark
  simp only [decide_eq_true_eq]
  split
  · assumption
  rw [ZMod.neg_val]
  split <;> omega

theorem chord_fold (j : ZMod N) : ‖root (nearZero j)-1‖ = ‖root j-1‖ := by
  unfold nearZero
  split
  · rfl
  rw [root_neg,← map_one (conj : ℂ →+* ℂ),← map_sub,Complex.norm_conj,map_one]

theorem root_multiple (c : ℕ) (j : ZMod N) : root ((c:ZMod N)*j) = root j^c := by
  rw [← nsmul_eq_mul]
  exact AddChar.map_nsmul_eq_pow _ _ _

theorem chord_sq (j : ZMod N) :
    ‖root j-1‖^2 = (2*Real.sin (Real.pi*j.val/N))^2 := by
  have hp : root j = Complex.exp ((↑(2*(Real.pi*j.val/N)):ℂ)*Complex.I) := by
    rw [root,ZMod.stdAddChar_apply,ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,root_norm,map_one (conj : ℂ →+* ℂ),
    mul_one,hp,Complex.exp_ofReal_mul_I_re,Complex.normSq_one,mul_pow,Real.sin_sq_eq_half_sub]
  ring

theorem chord (j : ZMod N) :
    4*(arc j:ℝ) ≤ N * ‖root j-1‖ := by
  let y := nearZero j
  let t := Real.pi*y.val/N
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have ht : t ≤ Real.pi/2 := by
    have hh : 2*(y.val:ℝ) ≤ N := by exact_mod_cast arc_half j
    unfold t
    rw [div_le_div_iff₀ hn (by norm_num : (0:ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
  have hs := Real.mul_le_sin (show 0 ≤ t by unfold t; positivity) ht
  have he : 2 * Real.sin t ≤ ‖root y-1‖ :=
    le_of_sq_le_sq (chord_sq y).symm.le (norm_nonneg _)
  rw [← chord_fold]
  calc
    _ = (N:ℝ) * (2*(2/Real.pi*t)) := by
      change 4*(y.val:ℝ) = _
      unfold t
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)).trans he) hn.le

end DOS

end Kondo
