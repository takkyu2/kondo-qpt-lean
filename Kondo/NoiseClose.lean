module

public import Kondo.NoiseLinear

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick

variable {I J D V : Type} {C : I → I → ℝ} {G H : List I → ℝ}
  {p : J → I} {a : J → ℝ} {K : J → J → ℝ} {W : List J}
  {r s b m t : ℝ}

theorem Test.limit {F : ℕ → ℝ} (hf : Tendsto F atTop (𝓝 m))
    (ht : ∀ n, Test C b r (F n) G) : Test C b r m G := by
  intro J p a K hk W
  exact ge_of_tendsto (hf.mul_const _) (Eventually.of_forall fun n => ht n hk W)

/-- A simultaneous bound. The bootstrap can range over spin tests,
low-energy suffixes, and components of a normalized difference. -/
theorem Gaussian.close {U : D → List I → ℝ} {w : D → ℝ}
    (h : Gaussian C b) (hc : ∀ x y, C y x = -C x y) (hs : ∀ d, Skew (U d))
    (hr0 : 0 ≤ r) (hw : ∀ d, 0 ≤ w d) (hg : ∃ M, 0 ≤ M ∧ ∀ d W, |U d W| ≤ M*w d*r^W.length)
    (h0 : ∀ d, |U d []| ≤ w d)
    (he : ∀ M : ℝ, 1 ≤ M → (∀ d, Test C b r (M*w d) (U d)) →
      ∀ d x, Test C b r ((1+(M-1)/2)*w d*r) (remainder C (U d) x)) :
    ∀ d, Test C b r (w d) (U d) := by
  obtain ⟨M,hM,hG⟩ := hg
  let R (n : ℕ) := 1 + M*((1:ℝ)/2)^n
  have hr (n : ℕ) : 1 ≤ R n := le_add_of_nonneg_right (by positivity)
  have hR (n : ℕ) : ∀ d, Test C b r (R n*w d) (U d) := by
    induction n with
    | zero =>
      intro d
      apply h.free (hs d)
      intro W
      refine (hG d W).trans ?_
      have hv := mul_nonneg (hw d) (pow_nonneg hr0 W.length)
      simp only [R,pow_zero,mul_one]
      linarith only [hv]
    | succ n ih =>
      intro d
      apply h.step hc (hs d) ((h0 d).trans (le_mul_of_one_le_left (hw d) (hr _)))
      intro x
      rw [show R (n+1) = 1+(R n-1)/2 by unfold R; rw [pow_succ]; ring]
      exact he _ (hr n) ih d x
  have ht : Tendsto R atTop (𝓝 (1:ℝ)) := by
    simpa [R] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul M |>.const_add 1
  intro d
  have hlim : Tendsto (fun n => R n*w d) atTop (𝓝 (w d)) := by simpa using ht.mul_const (w d)
  intro J p a K hk W
  exact ge_of_tendsto (hlim.mul_const _) (Eventually.of_forall fun n => hR n d hk W)

end Noise

end Kondo
