module

public import Kondo.RealVec

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp

namespace Flow

variable {I V : Type} [Fintype I] [Fintype V]

theorem estimate {x y : ℝ → I → ℝ} {b : ℝ} {k : ℝ → ℝ}
    (hb : 0 ≤ b)
    (hd : ∀ v i, HasDerivAt (fun s => x s i) (y v i) v)
    (hc : ∀ i, Continuous fun v => y v i)
    (hk : Continuous k) (hy : ∀ v ∈ Set.Icc 0 b, size (y v) ≤ k v) :
    size (x 0) ≤ size (x b) + ∫ v in (0:ℝ)..b, k v := by
  let z := x 0
  have hg : Continuous (fun v => z ⬝ᵥ y v) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (hc i))
  have hf : ∀ s ∈ Set.uIcc 0 b, HasDerivAt (fun v => z ⬝ᵥ x v) (z ⬝ᵥ y s) s := by
    intro s _
    exact HasDerivAt.fun_sum (u := univ) (A := fun i v => z i * x v i)
      (fun i _ => (hd s i).const_mul _)
  have hm := intervalIntegral.integral_mono_on hb (hg.neg.intervalIntegrable 0 b (μ := volume))
    ((continuous_const.mul hk : Continuous fun v => size z * k v).intervalIntegrable 0 b (μ := volume))
    (fun v hv => (neg_le_abs _).trans ((dot_le z (y v)).trans
      (mul_le_mul_of_nonneg_left (hy v hv) (nonneg z))))
  simp only [Pi.neg_apply,Pi.mul_apply] at hm
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hf (hg.intervalIntegrable _ _)] at hm
  change -(z ⬝ᵥ x b - z ⬝ᵥ z) ≤ _ at hm
  rw [dot_sq] at hm
  rcases (nonneg z).eq_or_lt with h|h
  · have hI := intervalIntegral.integral_nonneg (μ := volume) hb (fun v hv => (nonneg _).trans (hy v hv))
    exact h.ge.trans (add_nonneg (nonneg _) hI)
  apply le_of_mul_le_mul_left _ h
  change size z * size z ≤ _
  rw [mul_add]
  nlinarith [(le_abs_self _).trans (dot_le z (x b))]

end Flow

end Kondo
