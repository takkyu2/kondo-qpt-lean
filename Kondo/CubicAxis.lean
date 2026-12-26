module

public import Kondo.CubicStep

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

def bump (i : Period m) := (1+(root i).re)/2

def unitRow (v i : Cube m) := ((if i = 0 then 2 else 0 : ℝ) +
  (if i = v then 1 else 0) + (if i = -v then 1 else 0))/4

theorem unit_prob (v : Cube m) : Prob (unitRow v) := by
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · simp only [unitRow,neg_eq_iff_eq_neg,neg_neg,neg_zero]
    ring
  · unfold unitRow
    positivity
  simp only [total,unitRow,← sum_div,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
  norm_num

theorem unit_hat (v k : Cube m) : hat (unitRow v) k = (1+co k v)/2 := by
  simp only [hat,unitRow,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib,
    ite_mul,zero_mul,one_mul,sum_ite_eq',mem_univ,↓reduceIte,co_neg]
  rw [show co k 0 = 1 by simp [co]]
  ring

theorem bump_bounds (i : Period m) : 0 ≤ bump i ∧ bump i ≤ 1 := by
  obtain ⟨h1,h2⟩ := abs_le.mp ((Complex.abs_re_le_norm (root i)).trans_eq (root_norm _))
  unfold bump
  constructor <;> linarith

theorem bump_stable (m : ℕ) (a : Axis) : Cold.Stable (@basis m) (fun k => bump (k a)) := by
  have he (k : Cube m) : bump (k a) = hat (unitRow (delta (a,true))) k := by
    simp [unit_hat,co,char_delta,bump]
  simp_rw [he]
  exact (unit_prob _).stable

end Cubic

end Kondo
