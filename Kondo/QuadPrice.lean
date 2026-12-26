module

public import Kondo.QuadAlgebra

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

namespace Quad

theorem power_two {c : ℝ} :
    Quad (fun s : ℝ => 1 - c*s^2) 1 0 (-c) := by
  exact ⟨fun _ => -c,continuousAt_const,rfl,fun s => by simp only [smul_eq_mul];ring⟩

theorem pay {x c M : ℝ} (h : x ≤ Real.exp c * M) (hm : 0 ≤ M) (hc : c ≤ 1) :
    (1-c)*x ≤ M := by
  have hl : 1-c ≤ Real.exp (-c) := by linarith only [Real.add_one_le_exp (-c)]
  calc
    _ ≤ (1-c)*(Real.exp c*M) := mul_le_mul_of_nonneg_left h (by linarith)
    _ ≤ Real.exp (-c)*(Real.exp c*M) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = M := by rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

end Quad

end Pulse

end Kondo
