module

public import Kondo.EdgeMax
public import Kondo.CubeReflect
public import Kondo.Coarse

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Mirror

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

theorem twist_scale (J : V → V → ℝ) (η f : V → ℝ) (s : ℝ) :
    twist J η (s • f) = s • twist J η f := by
  funext i
  simp only [twist,Pi.smul_apply,smul_eq_mul,← mul_sub,mul_left_comm _ s,← Finset.mul_sum]

theorem edges_scale (J : V → V → ℝ) (f : V → ℝ) (s : ℝ) :
    edges J (s • f) = s^2 * edges J f := by
  simp only [edges,Pi.smul_apply,smul_eq_mul,← mul_sub,mul_left_comm _ s,
    mul_pow,← Finset.mul_sum]

theorem twist_cost {η : V → ℝ} (he : ∀ i, η i*η i = 1)
    (h : ∀ i, ∑ j, J i j ^ 2 ≤ 6) (f : V → ℝ) :
    ∑ i, (twist J η f i)^2 ≤ 6 * edges J f := by
  rw [edges,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [twist,mul_pow,pow_two (η i),he,one_mul]
  have hs := sum_mul_sq_le_sq_mul_sq univ (J i) (fun j => J i j * (f i - f j))
  simp only [← mul_assoc,← sq] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (h i) (sum_nonneg fun _ _ => sq_nonneg _))

theorem cube_unit {m : ℕ} (i j : Cube m) (h : cubeJ m i j ≠ 0) : |cubeJ m i j| = 1 := by
  obtain ⟨a,rfl⟩ := (cube_shell m).cover i j h
  exact (cube_shell m).unit i a

theorem cube_rows {m : ℕ} (i : Cube m) : ∑ j, cubeJ m i j ^ 2 ≤ 6 := by
  rw [← cube_abs i]
  refine sum_le_sum fun j _ => ?_
  by_cases h : cubeJ m i j = 0
  · simp [h]
  rw [← sq_abs,cube_unit i j h,one_pow]

end Pulse

end Kondo
