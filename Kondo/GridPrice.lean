module

public import Kondo.GridExcess
public import Kondo.GridGap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

def short (x : ℝ) := (∑ i ∈ range 80, x^i) + x^80/2

theorem sum_price (x : ℝ) : (1-x)⁻¹ ≤ short x + excess x := by
  by_cases hx : x = 1
  · norm_num [hx,short,excess]
  have ht := geom_sum_mul x 80
  apply le_of_eq
  unfold short excess
  field_simp [sub_ne_zero.mpr (Ne.symm hx)]
  linarith only [ht]

theorem hot (k : Cube m) (hx : 0 ≤ profile k) (hk : 0.97 ≤ γ k) :
    excess (profile k) ≤ γ k^180 * (1-γ k)⁻¹ / 2.35 := by
  have hy := le_of_abs_le (gamma_abs k)
  have hh := near_region k hk
  rcases hy.eq_or_lt with he|he
  · rw [he] at hh ⊢
    have h1 : profile k = 1 := by
      by_contra h
      have hz : k ≠ 0 := fun hh => h (by subst k; rw [profile_hat,hat_zero,(Routes.prob_ok m).2.2])
      unfold γ at he
      linarith only [he,Q_pos hz]
    norm_num [excess,h1]
  have hp := high_power hx hk hy hh
  have ht : profile k < 1 := by linarith only [hh,he]
  have hv : profile k^80 * (1+profile k)/2 ≤ γ k^180 := by
    linarith only [hp,mul_le_mul_of_nonneg_left ht.le (by positivity : 0 ≤ profile k^80)]
  unfold excess
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_div (γ k^180),mul_comm _ (2.35:ℝ)]
  exact div_le_div₀ (by positivity) hv (by positivity) hh

theorem price (k : Cube m) :
    (1-profile k)⁻¹ ≤ short (profile k) + 0.058*profile k^4 + γ k^180*(1-γ k)⁻¹/2.35 := by
  have hh := sub_nonneg.mpr (le_of_abs_le (gamma_abs k))
  have hn : 0 ≤ γ k^180*(1-γ k)⁻¹/2.35 := by positivity
  apply (sum_price _).trans
  rw [add_assoc]
  refine add_le_add_right ?_ _
  rcases le_total (profile k) 0 with hp|hp
  · exact (neg_part (abs_le.mp (profile_abs k)).1 hp).trans (le_add_of_nonneg_right hn)
  rcases le_total (γ k) 0.97 with hk|hk
  · exact (pos_part hp (away k hk)).trans (le_add_of_nonneg_right hn)
  exact (hot k hp hk).trans (le_add_of_nonneg_left (by positivity))

end Grid

end Kondo
