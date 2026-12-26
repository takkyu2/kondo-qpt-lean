module

public import Kondo.SumIso

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

variable {ω : Op V →ₗ[ℝ] ℝ} {d m k : ℝ} {r : V → ℝ}

/-- A free upper bound for the mixed correlation and hence for the spin
double commutator. It uses the same cutoff kernel in both terms. -/
def mixedMax (J : V → V → ℝ) (g u d m k : ℝ) (r : V → ℝ) (i j : V) :=
  lossR J d m k i + g * Real.sqrt 2 * r j * kernelNorm J d i +
    2*u * (∑ y, freeK J d y i * r y) + g * (kernelNorm J d i / 4)

theorem Direct.max_mixed (h : Direct ω J η g u d m k r) (hw : State ω)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hg : 0 ≤ g) (hd : 0 < d) (i j : V) :
    |crossed ω i j| ≤ mixedMax J g u d m k r i j := by
  have hη (y : V) : |η y| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,sq,hp.1,one_pow]
  have he : |leading J η (fun y => zz ω y j) d i| ≤ kernelNorm J d i / 4 := by
    rw [leading,kernelNorm,Finset.sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    have hk := (cutoff_kernel hj hp hd).2.1 y i
    rw [abs_mul,abs_mul,abs_mul,hη,hη,abs_of_nonneg hk,one_mul,one_mul,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (hw.zz_abs _ _) hk
  have h2 : |g * leading J η (fun y => zz ω y j) d i| ≤ g * (kernelNorm J d i / 4) := by
    rw [abs_mul,abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left he hg
  have h3 := (abs_sub _ _).trans (add_le_add (h.2.2 i j) h2)
  rw [add_sub_cancel_right] at h3
  exact h3

theorem Direct.slow (h : Direct ω J η g u d m k r) (hw : State ω)
    (hs : Isotropic ω) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hg : 0 ≤ g) (hd : 0 < d) (o : V → ℕ) (f : V → ℝ) :
    dirichlet (H o J g u) ω (M f) ≤
      ∑ i, g * (f i)^2 * mixedMax J g u d m k r i i := by
  rw [hs.f_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((neg_le_abs _).trans (h.max_mixed hw hj hp hg hd i i)) (by positivity)

end Kondo
