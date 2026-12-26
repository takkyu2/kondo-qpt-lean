module

public import Kondo.GroundGap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse



variable {V : Type} [Fintype V] {A X Y B N D : Op V} {e a d c : ℝ}
    {i : Config V} {ω : Op V →ₗ[ℝ] ℝ}

theorem quadratic_opt {x y z : ℝ} (hy : 0 ≤ y)
    (h : ∀ t : ℝ, 2*t*x - t^2*y ≤ z) : x^2 ≤ z*y := by
  rcases hy.eq_or_lt with hy|hy
  · subst y
    rw [mul_zero]
    by_cases hx : x = 0
    · simp [hx]
    have hh := h ((z+1)/(2*x))
    rw [mul_zero,sub_zero,show 2*((z+1)/(2*x))*x = z+1 by field_simp] at hh
    linarith
  have hh := h (x/y)
  rw [show 2*(x/y)*x - (x/y)^2*y = x^2/y by field_simp; ring] at hh
  exact (div_le_iff₀ hy).mp hh

theorem energy_nn (L : Levels A) (hi : L.e i = minEnergy A) (M : Op V) :
    0 ≤ column L i (Mᵀ * comm A M) := by
  rw [col_energy,hi,L.eq_min,L.avg_energy]
  exact sum_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (L.bottom_le _)) (sq_nonneg _)

theorem linear_opt (L : Levels A) (hi : L.e i = minEnergy A) (ha : 0 < a) (M : Op V)
    (h : ∀ N, 2*column L i (X*N) - a*column L i (Nᵀ * comm A N) ≤ c) :
    (column L i (X*M))^2 ≤ c * (a * column L i (Mᵀ * comm A M)) := by
  apply quadratic_opt (mul_nonneg ha.le (energy_nn L hi M))
  intro t
  have ht := h (t • M)
  simp only [comm,transpose_smul,mul_smul_comm,smul_mul_assoc,← smul_sub,map_smul,
    smul_eq_mul] at ht
  unfold comm
  linarith only [ht]

end Pulse

end Kondo
