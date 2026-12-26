module

public import Kondo.CubicQpos
public import Kondo.CubicProb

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

def lazyRow (m : ℕ) (i : Cube m) := ((if i = 0 then 6 else 0) + near m i)/12

def hold (k : Cube m) := 1-Q k/12

theorem near_total (m : ℕ) : total (near m) = 6 := cube_sq 0

theorem lazy_prob (m : ℕ) : Prob (lazyRow m) := by
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · simp only [lazyRow,neg_eq_zero,near_sym m i]
  · unfold lazyRow near
    positivity
  unfold total lazyRow
  rw [← sum_div,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]
  change (6 + total (near m))/12 = 1
  rw [near_total]
  norm_num

theorem lazy_hat (m : ℕ) : @hold m = hat (lazyRow m) := by
  funext k
  have ht : ∑ i, near m i = 6 := near_total m
  simp only [hold,Q,energy,ht,hat,lazyRow,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib,
    ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte,co,char_zero,Complex.one_re,mul_one]
  ring

theorem hold_bounds (k : Cube m) : 0 ≤ hold k ∧ hold k ≤ 1 := by
  have hh : Q k ≤ ∑ _ : Axis, (4:ℝ) := by
    rw [qaxis]
    refine sum_le_sum fun i _ => ?_
    have hl := (Complex.abs_re_le_norm (root (k i))).trans_eq (root_norm _)
    linarith only [(abs_le.mp hl).1]
  norm_num [Axis] at hh
  unfold hold
  constructor <;> linarith [Q_nn k]

theorem hold_zero (m : ℕ) : hold (0 : Cube m) = 1 := by
  simp [hold,qaxis]

theorem hold_stable (m n : ℕ) : Cold.Stable (@basis m) (fun k => hold k ^ n) := by
  rw [lazy_hat m]
  exact Cold.Stable.pow (near_eigen m) (lazy_prob m).stable _

end Cubic

end Kondo
