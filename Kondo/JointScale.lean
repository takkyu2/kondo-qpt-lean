module

public import Kondo.JointMass

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Joint

open Real Diffusion Infra Trinomial

variable {V : Type} [Fintype V] [DecidableEq V]
  {K U : V → V → ℝ} {T : Matrix V V ℝ} {e τ η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {m : ℕ} {A D C c I b g q a u v r ε : ℝ}

theorem scale (hc : 0 < c) (hC : c ≤ C) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hr : 0 ≤ r) (h : C-√C*I ≤ b+√(u+v*C)*r) :
    c-√c*I ≤ b+√(u+v*c)*r := by
  have hp := hc.trans_le hC
  have hs := sqrt_le_sqrt hC
  have h1 : √(u+v*C)*√c ≤ √(u+v*c)*√C := by
    rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
    apply sqrt_le_sqrt
    linarith only [mul_le_mul_of_nonneg_left hC hu]
  have h2 : c*√C ≤ C*√c := by
    calc
      _ = √c*(√c*√C) := by rw [← mul_assoc,Real.mul_self_sqrt hc.le]
      _ ≤ √C*(√c*√C) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by rw [mul_left_comm,Real.mul_self_sqrt hp.le,mul_comm]
  apply (mul_le_mul_iff_left₀ (sqrt_pos.mpr hp)).mp
  linarith only [mul_le_mul_of_nonneg_right h (sqrt_nonneg c),h2,
    mul_le_mul_of_nonneg_left hs hb,mul_le_mul_of_nonneg_right h1 hr]

omit [DecidableEq V] in
theorem count_le [Nonempty V] (h : Regular K (value K)) : Infra.count K ≤ value K := by
  have hl : offMass K ≤ ∑ i, ∑ j, K j i := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · exact h.nn _ _
    exact le_rfl
  rw [sum_comm] at hl
  exact div_le_div_of_nonneg_right hl (by positivity)

def rem (m : ℕ) := (√2*((5/6:ℝ)*(1/√((m:ℝ)-1)))+(5/12:ℝ)/m)/2

theorem rem_le (hm : 1 < m) : Diffusion.remainder m ≤ rem m := by
  unfold Diffusion.remainder rem Trinomial.drop
  gcongr
  exact back_upper (by omega)

theorem rem_nonneg (m : ℕ) : 0 ≤ rem m := by
  unfold rem
  positivity

end Joint

end Kondo
