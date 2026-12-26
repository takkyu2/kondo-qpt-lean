module

public import Kondo.ModeTotal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Infra

open Readout Real

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {η e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {D N C δ q d m r x y z : ℝ}

theorem surplus_nn (hy : 0 ≤ y) (hm : 0 ≤ m) : 0 ≤ surplus y m r :=
  div_nonneg (sq_nonneg _) (by positivity)

theorem expense (hy : 0 ≤ y) (hm : 0 ≤ m) (hx : 0 ≤ x) :
    y*(x-x^2/2)*m ≤ surplus y m r + x*√(y*r)/2 := by
  rcases (mul_nonneg hy hm).eq_or_lt with h|h
  · have hs : 0 ≤ surplus y m r + x*√(y*r)/2 :=
      add_nonneg (surplus_nn hy hm) (by positivity)
    rw [mul_right_comm,← h,zero_mul]
    exact hs
  let t := max 0 (y*m-√(y*r)/2)
  have hp : (y*m-√(y*r)/2)*x ≤ t*x := mul_le_mul_of_nonneg_right (le_max_right _ _) hx
  simp only [surplus,Nat.cast_ofNat]
  rw [← sub_le_iff_le_add,le_div_iff₀ (by rw [mul_assoc]; positivity : 0 < 2*y*m)]
  change _ ≤ t^2
  nlinarith only [sq_nonneg (y*m*x-t),mul_le_mul_of_nonneg_left hp h.le]

theorem factor (hD : 0 < D) (hd : 0 ≤ d) (hC : 0 ≤ C) (hr : r ≤ 4*(D*C)) :
    √(D*d*r)/2 ≤ D*√C*√d := by
  have hh := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr (mul_nonneg hD.le hd))
  rw [show D*d*(4*(D*C)) = (2*(D*√C*√d))^2 by
    simp only [mul_pow,Real.sq_sqrt hC,Real.sq_sqrt hd]; ring,
    Real.sqrt_sq (by positivity)] at hh
  linarith

end Infra

end Kondo
