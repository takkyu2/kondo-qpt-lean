module

public import Kondo.ConeSeries
public import Kondo.SpinWard

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Hot

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X Y B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m n : ℕ}
  {S R : Finset V} {i j : V}

open Slab Pulse

theorem kms (A P X : Op V) (T : ℝ) :
    gibbs A T false (motion A P (1/T) * X) = gibbs A T false (X * P) := by
  simp only [gibbs_trace,selectQ,Bool.false_eq_true,↓reduceIte,one_mul,mul_one,heat,
    motion,neg_div,neg_smul]
  rw [← mul_assoc,← mul_assoc,← mul_assoc,exp_cancel,one_mul,
    Matrix.trace_mul_cycle',mul_assoc]

theorem summation (ha : LocalCost o A 14) (hs : Aᵀ = A) (ht : 512 ≤ T)
    (hi : Confined o {i} X) (hc : Cap X 1) :
    HasSum (ray A X (1/T)) (motion A X (1/T)) := by
  have hT : 0 < T := by linarith
  have h (n : ℕ) : Cap (ray A X (1/T) n) ((1/8:ℝ)^n) := by
    have hb := nested ha hi hc (s := 1) (by simp) n
    have he : 1/T*(2*14) ≤ 1/8 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hT]
      linarith
    refine (hb.scale _).mono (le_trans ?_ (pow_le_pow_left₀ (by positivity) he n))
    rw [abs_of_nonneg (by positivity : 0 ≤ (1/T)^n / n.factorial),
      rise,Nat.one_ascFactorial,mul_pow (1/T) (2*14)]
    have hn : 0 < (n.factorial:ℝ) := by positivity
    exact le_of_eq (by field_simp)
  have hm := Cap.summable h (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨L⟩ := Levels.exists_of_symm hs
  convert hm.hasSum using 1
  apply rep_inj L
  ext j k
  exact (ray_chart L _ _ j k).unique (hm.hasSum.map (coeff L j k) (coeff L j k).continuous)

theorem thermal_sum (ha : LocalCost o A 14) (hs : Aᵀ = A) (ht : 512 ≤ T)
    (hi : Confined o {i} X) (hc : Cap X 1) (Y : Op V) :
    HasSum (fun n => gibbs A T false (ray A X (1/T) n * Y))
      (gibbs A T false (Y*X)) := by
  rw [← kms]
  have h := (summation ha hs ht hi hc).mul_right Y
  exact h.map (gibbs A T false) (gibbs A T false).continuous_of_finiteDimensional

end Hot

end Kondo
