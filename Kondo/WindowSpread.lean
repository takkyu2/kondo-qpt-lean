module

public import Kondo.WindowWeights

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Window

open Kondo.Cubic DOS Real Routes CWalk
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ} {u w f : Cube m → ℝ}

theorem scale_pair (h : Size m d) (i : Cube m) (hi : i ≠ 0) :
    τ (fun k : Cube m => scale (p d k)) + |coeff (fun k => scale (p d k)) i| ≤ 8.4 := by
  rw [scale_coeff d i hi,abs_of_nonneg (by
    have h₁ := power_nonneg h 1 i
    have h₂ := power_nonneg h 2 i
    have h₃ := power_nonneg h 3 i
    have h₄ := power_nonneg h 4 i
    positivity)]
  rcases p_edge h i with he|⟨a,rfl⟩
  · rw [power_one h]
    have h₂ : power d 2 i ≤ 0.1125 := (even d 1 i).trans (moment2 h)
    have h₄ : power d 4 i ≤ 0.0365 := (even d 2 i).trans (moment4 h)
    linarith only [scale_mean h,he,h₂,third h i,h₄]
  have ht (n : ℕ) : 0.8068 * power d n (delta a : Cube m) ≤ M m d (n+1) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num)).mp (power_near h n a)
  have h₁ := (ht 1).trans (moment2 h)
  have h₂ := (ht 2).trans (moment3 h)
  have h₃ := (ht 3).trans (moment4 h)
  have h₄ := (ht 4).trans (moment5 h)
  linarith only [scale_mean h,h₁,h₂,h₃,h₄]

theorem scale_sym (d : ℝ) : Sym (fun k : Cube m => scale (p d k)) :=
  fun i => congrArg scale (hat_sym _ i)

theorem spread (h : Size m d) (i j : Cube m) :
    (∑ k, scale (p d k)*(basis k i*cubeColor i-basis k j*cubeColor j)^2) ≤ 16.8 := by
  by_cases hij : i=j
  · norm_num [hij]
  have ha := (cube_bip m).1
  have hi : cubeColor i * cubeColor i = 1 := ha i
  have hj : cubeColor j * cubeColor j = 1 := ha j
  have hc : |cubeColor i * cubeColor j| = 1 := by
    rw [abs_mul,show |cubeColor i| = 1 by nlinarith [sq_abs (cubeColor i),abs_nonneg (cubeColor i)],
      show |cubeColor j| = 1 by nlinarith [sq_abs (cubeColor j),abs_nonneg (cubeColor j)],mul_one]
  let w := fun k : Cube m => scale (p d k)
  have he (k : Cube m) : w k*(basis k i*cubeColor i-basis k j*cubeColor j)^2 =
      w k*(basis k i*basis k i) + w k*(basis k j*basis k j)
        - 2*(cubeColor i*cubeColor j)*(w k*(basis k i*basis k j)) := by
    rw [sub_sq,mul_pow,mul_pow,sq (cubeColor i),sq (cubeColor j),hi,hj]
    ring
  change ∑ k, w k*_ ≤ _
  simp only [he,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum]
  have hc' (x y : Cube m) : ∑ k, w k*(basis k x*basis k y) = coeff w (x-y) := by
    simp only [← mul_assoc]
    exact (scale_sym d).coeff x y
  simp only [hc',sub_self,coeff_zero]
  have hh := (abs_le.mp (show |cubeColor i*cubeColor j * coeff w (i-j)| ≤ |coeff w (i-j)| by
    rw [abs_mul,hc,one_mul])).1
  linarith only [hh,scale_pair h (i-j) (sub_ne_zero.mpr hij)]

end Window

end Kondo
