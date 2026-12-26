module

public import Kondo.ColdApprox
public import Kondo.LogScale
public import Kondo.BandCap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Cubic

open DOS Real
open scoped ComplexConjugate

variable {m n N : ℕ} {d s x y g T : ℝ} {K : Cube m → Cube m → ℝ}
  {w f v : Cube m → ℝ}

variable {a : ℝ}

theorem log_scale : 2 ≤ Real.log (20/(1/2^62)) ∧ Real.log (20/(1/2^62)) ≤ 46 := by
  rw [show (20:ℝ)/(1/2^62) = 5/4 * 2^66 by norm_num,log_mul (by norm_num) (by norm_num),
    Real.log_pow,Nat.cast_ofNat]
  constructor
  · linarith [log_two_gt_d9,log_nonneg (by norm_num : (1:ℝ) ≤ 5/4)]
  linarith [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)]

theorem tiny (hg : 0 < g) (hl : g ≤ 1/2^62) :
    exchangeErrorScale g ≤ 46/10^17 := by
  rw [exchangeErrorScale,Nat.cast_ofNat]
  apply (DOS.scaled_square hg hl log_scale.1).trans
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [log_scale.1]) log_scale.2 2)
    (by norm_num : (0:ℝ) ≤ 1/2^62)).trans (by norm_num)

theorem err_bound (hg : 0 < g) (hl : g ≤ 1/2^62) (ha : 0 ≤ a) (hu : a ≤ 1/1400) :
    Cold.err g a ≤ 0.00000592 := by
  rw [Cold.err]
  linarith only [tiny hg hl,pow_le_pow_left₀ ha hu 2]

theorem range_T (hg : 0 < g) (hl : g ≤ 1/2^62) (ht : T ≤ g^2/160) :
    T ≤ g/40 := by
  nlinarith only [ht,hg,mul_le_mul_of_nonneg_left hl hg.le]

end Cubic

end Kondo
