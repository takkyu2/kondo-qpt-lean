module

public import Kondo.RepMixed
public import Kondo.ColdShift

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Rep

open Kondo.Flow

open DOS Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J K R : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {ω : Op V →ₗ[ℝ] ℝ}
  {g u a b c d r s t T ℓ : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

open Diffusion

theorem combine (hg : 0 < g) (hv : |s| = 1)
    (ha : 0 ≤ a) (hl : a ≤ 1/1400) (hu : 0 ≤ u) (hu' : u ≤ 1/2^72)
    (hb : |b| ≤ 0.094*g) (h : |b + g*c| ≤ 4/10^18*g)
    (hy : |r-((1-a*u/4)*b+a*g/8*d)| ≤ 11.5*g*a^2) :
    |g⁻¹ * (-(s)*r) - (s*c-a/8*(s*d))| ≤ 0.00000592 := by
  have he : g⁻¹ * (-s*r) - (s*c-a/8*(s*d)) =
      -s * (((r-((1-a*u/4)*b+a*g/8*d)) + (b+g*c)) + (-(a*u/4)*b))/g := by
    field_simp
    ring
  rw [he,abs_div,abs_mul,abs_neg,hv,one_mul,abs_of_pos hg,div_le_iff₀ hg]
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_)
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ a*u/4)]
  have hc := mul_le_mul (mul_le_mul hl hu' hu (by norm_num)) hb (abs_nonneg _) (by norm_num)
  linarith only [hc,h,hy,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hl 2) hg.le,hg]

end Rep

end Kondo
