module

public import Kondo.Cut

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Set Real
open scoped Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Conduct

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {s z d b : ℝ}
  {f : V → D → V} {A B : Matrix V V ℂ}

variable {a x : ℝ}

def primitive (a x : ℝ) :=
  (x/(x^2+a^2) + arctan (x/a)/a)/(2*a^2)

theorem derive (ha : 0 < a) (x : ℝ) :
    HasDerivAt (primitive a) ((1/(x^2+a^2))^2) x := by
  have h1 := (hasDerivAt_id' x).div (((hasDerivAt_id' x).pow 2).add_const (a^2))
    (by change x^2+a^2 ≠ 0; positivity)
  have h2 := ((hasDerivAt_arctan (x/a)).comp x ((hasDerivAt_id' x).div_const a)).div_const a
  convert (h1.add h2).div_const (2*a^2) using 1
  · rfl
  simp only [Pi.pow_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one]
  field_simp
  ring

theorem prim_limit (ha : 0 < a) :
    Tendsto (primitive a) atTop (𝓝 (π/(4*a^3))) := by
  have h1 : Tendsto (fun x : ℝ => x/(x^2+a^2)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      exact div_nonneg hx.le (by positivity)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [← one_div,div_le_div_iff₀ (by positivity) hx]
    nlinarith
  have h2 := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_id.atTop_div_const ha)
  rw [show π/(4*a^3) = (0+π/2/a)/(2*a^2) by field_simp; ring]
  exact (h1.add (h2.div_const a)).div_const _

theorem prim_bound (ha : 0 < a) (hd : 0 < d) : primitive a d ≤ d / a^4 := by
  have h1 : d/(d^2+a^2) ≤ d/a^2 := div_le_div_of_nonneg_left hd.le (by positivity)
    (by nlinarith)
  have h2 := div_le_div_of_nonneg_right (arctan_le_self (show 0 ≤ d/a by positivity)) ha.le
  exact (div_le_div_of_nonneg_right (add_le_add h1 h2) (by positivity : 0 ≤ 2*a^2)).trans_eq
    (by field_simp; ring)

end Conduct

end Kondo
