module

public import Kondo.GapFunc
public import Kondo.FreqCode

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

open Real

theorem rootRe (i : ZMod N) :
    (root i).re = cos (2*π/3*(3*(arc i:ℝ)/N)) := by
  have h : (root i).re = (root (nearZero i)).re := by
    unfold nearZero
    split
    · rfl
    rw [root_neg,Complex.conj_re]
  rw [h]
  have he : root (nearZero i) =
      Complex.exp ((↑(2*π/3*(3*(arc i:ℝ)/N)):ℂ)*Complex.I) := by
    rw [root,ZMod.stdAddChar_apply,ZMod.toCircle_apply]
    congr 1
    unfold arc
    push_cast
    ring
  rw [he,Complex.exp_ofReal_mul_I_re]

theorem rootGap (i : ZMod N) :
    ‖1+root i‖^2 - 1 = 1 + 2*cos (2*π/3*(3*(arc i:ℝ)/N)) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_one,
    Complex.normSq_eq_norm_sq,root_norm,one_mul,Complex.conj_re,rootRe]
  ring

theorem gap_left (hs : 0 < s) (i : ZMod N) (hi : 3*arc i ≤ N) :
    1/gapD s ‖1+root i‖ ≤ profile s (3*(↑(N/3-arc i):ℝ)/N) + 0.05 := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  let d : ℝ := 1 - 3*(arc i:ℝ)/N
  have hd : 0 ≤ d := by
    unfold d
    rw [sub_nonneg,div_le_iff₀ hn,one_mul]
    exact_mod_cast hi
  have hh : d ≤ 1 := sub_le_self _ (by positivity)
  have ht : d ≤ |‖1+root i‖^2-1| * (0.285+0.05*d) := by
    have he := left_tight hd hh
    rwa [rootGap,show 3*(arc i:ℝ)/N = 1-d by unfold d; ring]
  refine (profile_bound (by norm_num) hs hd ht).trans (add_le_add_left
    (profile_mono hs (by positivity) ?_) _)
  unfold d
  rw [Nat.cast_sub (by omega)]
  field_simp
  have hq : 3 * (↑(N/3):ℝ) ≤ N := by exact_mod_cast (show 3*(N/3) ≤ N by omega)
  linarith

theorem gap_right (hs : 0 < s) (i : ZMod N) (hi : N < 3*arc i) :
    1/gapD s ‖1+root i‖ ≤ profile s (3*(↑(arc i-(N/3+1)):ℝ)/N) + 0.52 := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  let d : ℝ := 3*(arc i:ℝ)/N-1
  have hd : 0 ≤ d := by
    unfold d
    rw [sub_nonneg,le_div_iff₀ hn,one_mul]
    exact_mod_cast hi.le
  have hh : d ≤ 1/2 := by
    unfold d
    rw [sub_le_iff_le_add,div_le_iff₀ hn]
    have hu : 2*(arc i:ℝ) ≤ N := by exact_mod_cast arc_half i
    linarith
  have ht : d ≤ |‖1+root i‖^2-1| * (0.285+0.52*d) := by
    have he := right_tight hd hh
    rwa [rootGap,show 3*(arc i:ℝ)/N = 1+d by unfold d; ring]
  refine (profile_bound (by norm_num) hs hd ht).trans (add_le_add_left
    (profile_mono hs (by positivity) ?_) _)
  unfold d
  rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  field_simp
  have hq : (N:ℝ) ≤ 3 * ((↑(N/3):ℝ)+1) := by exact_mod_cast (show N ≤ 3*(N/3+1) by omega)
  linarith

end DOS

end Kondo
