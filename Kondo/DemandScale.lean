module

public import Kondo.CubicGreen

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace OrderingField

open Thermo Readout

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m : ℕ}

theorem log_price (m : ℕ) :
    Real.log ((Fintype.card (Cube m):ℝ)+1) ≤ 4*((4*m+6:ℕ):ℝ) := by
  rw [Cubic.volume_eq]
  let x := ((4*m+6:ℕ):ℝ)
  have hx : 1 ≤ x := by unfold x; exact_mod_cast (by omega : 1 ≤ 4*m+6)
  have hp : 0 < x := by linarith only [hx]
  have hy : 1 ≤ x^3 := one_le_pow₀ hx
  have ht := Real.log_le_log (by positivity : 0 < x^3+1)
    (show x^3+1 ≤ 2*x^3 by linarith only [hy])
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat] at ht
  change Real.log (x^3+1) ≤ 4*x
  linarith only [ht,Real.log_le_sub_one_of_pos hp,hx,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem surface (hh : 0 < h) :
    ∀ᶠ m : ℕ in atTop, ((4*m+6:ℕ):ℝ) ≤ h*(Fintype.card (Cube m):ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/h)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [Cubic.volume_eq]
  let x := ((4*m+6:ℕ):ℝ)
  have hx : 1 ≤ x := by unfold x; exact_mod_cast (by omega : 1 ≤ 4*m+6)
  have hs : (n:ℝ) ≤ x := by unfold x; exact_mod_cast (by omega : n ≤ 4*m+6)
  have ht := (div_lt_iff₀ hh).mp (hn.trans_le hs)
  have ho : 1 ≤ h*x^2 := by
    linarith only [ht,mul_le_mul_of_nonneg_left (show x ≤ x^2 by nlinarith only [hx]) hh.le]
  change x ≤ h*x^3
  linarith only [mul_le_mul_of_nonneg_right ho (by linarith only [hx] : 0 ≤ x)]

theorem surface_price (hh : 0 < h) (hg : g ≤ 1) :
    ∀ᶠ m : ℕ in atTop, ∀ T : ℝ, 0 < T → T ≤ 1 →
    3*T*Real.log ((Fintype.card (Cube m):ℝ)+1) + 5*T + g ≤
      0.00004 * h * (Fintype.card (Cube m):ℝ) := by
  filter_upwards [surface (show 0 < 0.000002*h by positivity)] with m hm
  intro T ht ht'
  have hn : 1 ≤ ((4*m+6:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 4*m+6)
  have he := mul_le_mul_of_nonneg_left (log_price m) ht.le
  have hv := mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ ((4*m+6:ℕ):ℝ))
  linarith only [he,hv,ht',hg,hn,hm]

end OrderingField

end Kondo
