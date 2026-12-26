module

public import Kondo.BitRaw
public import Kondo.BitScale

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold Clifford Mirror

variable {V : Type} [Fintype V] {A : Op V} (o : V → ℕ)

theorem slabHeat_eq (A : Op V) (a : ℝ) : slabHeat A (a/2) = heat ((a/2) • A) 1 := by
  rw [slabHeat,heat,div_one,smul_smul,neg_one_mul]

theorem normalized_zero (hA : Aᵀ = A) (a : ℝ) :
    slabStep o A a 0 = heat ((a/2) • A) 1 * heat ((a/2) • A) 1 := by
  rw [slabStep,smul_zero,step_vac o hA,← slabHeat_eq]
  rfl

theorem normalized_deriv (hA : Aᵀ = A) {a : ℝ} (ha : 0 < a) (w : V → ℝ) :
    HasDerivAt (fun s : ℝ => slabStep o A a (s • w))
      (heat ((a/2) • A) 1 * (∑ i, w i • Slab.slab A o a i) * heat ((a/2) • A) 1) 0 := by
  have hd := step_deriv o hA (a/2) ((a^2)⁻¹ • w)
  have he : plane A o a ((a^2)⁻¹ • w) = (a^2)⁻¹ • plane A o a w := by
    simp only [plane,Finset.smul_sum,Pi.smul_apply,smul_eq_mul,mul_smul]
  rw [show 2 * (a/2) = a by ring] at hd
  rw [he,mul_smul_comm,smul_mul_assoc,smul_smul,mul_inv_cancel₀ (by positivity),one_smul,
      slabHeat_eq] at hd
  simp only [slabStep,smul_comm ((a^2)⁻¹)]
  exact hd

end Pulse

end Kondo
