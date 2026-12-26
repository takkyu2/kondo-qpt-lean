module

public import Kondo.ColdTest

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Cold

open Diffusion

variable {V : Type} [Fintype V] {o : V → ℕ} {J K P : V → V → ℝ} {η q w f : V → ℝ}
  {A B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {X Y : Matrix V V ℝ}
  {a b c d s r z g T : ℝ}

theorem square_bound (hg : 0 < g) (ht : T ≤ g^2/160) (hq : 0 < z) (hs : 0 ≤ s)
    (hd : d ≤ 0.094*g^2) (hr : 0 ≤ r) (hr' : r ≤ 701)
    (h : (z*b)^2 ≤ r*z*(d+2*T*s)) :
    z * (g⁻¹*b)^2 ≤ 66+8.77*s := by
  have hx : d+2*T*s ≤ g^2*(0.094+s/80) := by
    linarith only [hd,mul_le_mul_of_nonneg_right ht hs]
  have hy : (z*b)^2 ≤ 701*z*(g^2*(0.094+s/80)) :=
    h.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr' hq.le) (by positivity)))
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < z*g^2)).mp
  calc
    _ = (z*b)^2 := by field_simp
    _ ≤ _ := by
      apply hy.trans
      linarith only [show 0 ≤ z*g^2*s by positivity,show 0 ≤ z*g^2 by positivity]

theorem absorb {u : ℝ} (hq : 0 < z) (hu : |u| ≤ 1)
    (h : z*b^2 ≤ 66+8.77*s) (hs : 0 ≤ s) (hc : 0.112 ≤ c) :
    u*b ≤ c/2*(u^2*s) + 0.4+42/z := by
  have h1 : z*(u*b)^2 ≤ 66+8.77*(u^2*s) := by
    have h2 : u^2 ≤ 1 := by nlinarith [sq_abs u,abs_nonneg u]
    linarith only [h2,mul_le_mul_of_nonneg_left h (sq_nonneg u)]
  rw [← sub_le_iff_le_add',le_div_iff₀ hq]
  have h2 := mul_le_mul_of_nonneg_right hc (show 0 ≤ u^2*s*z by positivity)
  linarith only [h2,mul_le_mul_of_nonneg_right h1 hq.le,
    sq_nonneg (3*z*(u*b)/500-1/2),hq,
    show 0 ≤ u^2*s*z by positivity]

end Cold

end Kondo
