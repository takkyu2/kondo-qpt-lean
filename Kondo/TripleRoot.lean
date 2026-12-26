module

public import Kondo.HoneyMode
public import Kondo.Chord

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

theorem triple_root {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z^3-1‖ ≤ 6*‖1+z+w‖ := by
  have hu : z * conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  have he : z^2+z+1 = ((1+z)*conj (1+z)-1)*z := by
    rw [map_add,map_one]
    linear_combination -(1+z)*hu
  have hh : |‖1+z‖ - 1| ≤ ‖1+z+w‖ := by
    simpa only [norm_neg,hw,sub_neg_eq_add] using abs_norm_sub_norm_le (1+z) (-w)
  have h1 : ‖z-1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,hz]
    norm_num
  have h2 : ‖1+z‖ + 1 ≤ 3 := by
    linarith [norm_add_le (1:ℂ) z,norm_one (α := ℂ)]
  rw [show z^3-1 = (z-1)*(z^2+z+1) by ring,he,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    norm_mul,norm_mul,hz,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_one,show ‖1+z‖^2-1 = (‖1+z‖-1)*(‖1+z‖+1) by ring,
    abs_mul,abs_of_nonneg (show 0 ≤ ‖1+z‖+1 by positivity)]
  refine le_trans ?_ (show 2*(‖1+z+w‖*3) ≤ 6*‖1+z+w‖ by linarith)
  exact mul_le_mul h1 (mul_le_mul hh h2 (by positivity) (norm_nonneg _))
    (by positivity) (by norm_num)

theorem triple_arc (i j : ZMod N) :
    (arc (((3:ℕ):ZMod N)*i):ℝ) ≤ (3/2) * N * ‖honeyF (i,j)‖ := by
  have hh := chord (((3:ℕ):ZMod N)*i)
  rw [root_multiple] at hh
  have ht := triple_root (root_norm i) (root_norm j)
  change (arc (((3:ℕ):ZMod N)*i):ℝ) ≤ (3/2) * N * ‖1 + root i + root j‖
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  exact (hh.trans (mul_le_mul_of_nonneg_left ht (by positivity))).trans_eq (by ring)

end DOS

end Kondo
