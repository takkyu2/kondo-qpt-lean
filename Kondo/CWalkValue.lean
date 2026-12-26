module

public import Kondo.CWalkCert
public import Kondo.CWalkPartial

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CWalk

open DOS Kondo.Cubic Real Reverse
open scoped ComplexConjugate

variable {m n l i j r N : ℕ} {s d g : ℝ}

theorem μ_code (n : ℕ) : μ n = closed n / (36:ℝ)^n := by
  rw [μ,Trinomial.back,wall_formula,closed_cast,div_mul_div_comm,← mul_pow]
  norm_num

theorem value_code (l : ℕ) :
    value l = Reverse.weighted code 576 l / (576:ℝ)^l := by
  have ht := Reverse.weighted_sum code (by norm_num : 0 < 576) l
  simp only [Nat.cast_ofNat] at ht
  rw [value,ht]
  refine sum_congr rfl fun j _ => ?_
  rw [μ_code,wall_formula,code,Nat.cast_mul,pow_mul,div_mul_div_comm,← mul_pow]
  norm_num

theorem value_bounds : 1.115069 ≤ value 320 ∧ value 320 ≤ 1.115070 := by
  have h : (1115069:ℝ) * 576^320 ≤ Reverse.weighted code 576 320 * (1000000:ℝ) ∧
      Reverse.weighted code 576 320 * (1000000:ℝ) ≤ 1115070 * 576^320 := by exact_mod_cast prefix_cert
  rw [value_code,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  generalize Reverse.weighted code 576 320 = a at *
  generalize (576:ℝ)^320 = v at *
  constructor <;> linarith

end CWalk

end Kondo
