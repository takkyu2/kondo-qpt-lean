module

public import Kondo.MeterPrefix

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
 {w v : List I → ℝ}

theorem Charge.scale_add (h : Charge w) (hm : 0 ≤ m) (a : ℝ) :
    Charge (fun A => m * (a+w A)) := by
  refine ⟨fun A => mul_le_mul_of_nonneg_left (add_le_add_right (h.init A) _) hm,?_⟩
  intro A B hab
  rw [h.perm hab]

theorem Gaussian.cost {U : D → List I → ℝ} {f : D → List I → ℝ} {a : D → ℝ}
    (h : Gaussian C b) (hc : ∀ x y, C y x = -C x y) (hs : ∀ d, Skew (U d))
    (hb : 0 ≤ b) (hr : 0 ≤ r) (ha : ∀ d, 0 ≤ a d)
    (hf : ∀ d, Charge (f d)) (hw : ∀ d, 0 ≤ f d [])
    (hg : ∀ d, Test C b r (m*a d) (U d)) (hm : 0 ≤ m)
    (h0 : ∀ d, |U d []| ≤ a d * f d [])
    (he : ∀ M : ℝ, 0 ≤ M → (∀ d, Meter C b r (fun A => a d*(M+f d A)) (U d)) →
      ∀ d x, Meter C b r (fun A => a d*(M/2+f d (x::A))*r) (remainder C (U d) x)) :
    ∀ d, Meter C b r (fun A => a d * f d A) (U d) := by
  let R (n : ℕ) := m*((1:ℝ)/2)^n
  have hr' (n : ℕ) : 0 ≤ R n := by unfold R; positivity
  have hR (n : ℕ) : ∀ d, Meter C b r (fun A => a d*(R n+f d A)) (U d) := by
    induction n with
    | zero =>
      intro d
      apply (hg d).meter.mono hb hr
      intro A
      simp only [R,pow_zero,mul_one,mul_add]
      linarith only [mul_nonneg (ha d) ((hw d).trans ((hf d).init A))]
    | succ n ih =>
      intro d
      apply h.meter hc (hs d) ((hf d).scale_add (ha d) _)
      · exact (h0 d).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hr' _)) (ha d))
      rw [show R (n+1) = R n/2 by unfold R;rw [pow_succ];ring]
      exact he _ (hr' _) ih d
  have ht : Tendsto R atTop (𝓝 (0:ℝ)) := by
    simpa [R] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul m
  intro d J p u K hk W
  have hl : Tendsto (fun n => a d*(R n+f d (W.map p))) atTop (𝓝 (a d*f d (W.map p))) := by
    simpa using (ht.add_const (f d (W.map p))).const_mul (a d)
  exact ge_of_tendsto (hl.mul_const _) (Eventually.of_forall fun n => hR n d hk W)

end Noise

end Kondo
