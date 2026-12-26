module

public import Kondo.UniformMix

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {g u d s m k b T : ℝ} {A : Op V} {ω : Op V →ₗ[ℝ] ℝ}

namespace Flow

theorem zero_cost (m : ℝ) (e y : V → ℝ) : cost 0 0 m e y ≤ 2 * size y := by
  have ha : size (band e y - hi 0 e y) ≤ size y := by
    apply contract
    intro i
    rw [Pi.sub_apply,band,hi]
    split
    · rename_i h
      simp [fermi,h]
    · rw [sub_zero,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (by
        rw [abs_of_nonneg (f_pos _ _)]
        exact f_le _ _)
  have hb : size (damp e (hi 0 e y) 0) ≤ size y := by
    apply contract
    intro i
    simp only [damp,zero_mul,neg_zero,Real.exp_zero,one_mul,hi]
    split <;> simp
  rw [cost,intervalIntegral.integral_same,mul_zero,add_zero,two_mul]
  exact add_le_add ha hb

theorem bare_row {U : Matrix V V ℝ} (h : U * Uᵀ = 1) (i : V) : size (U i) = 1 := by
  apply (sq_eq_sq₀ (nonneg _) zero_le_one).mp
  rw [← dot_sq,one_pow]
  change (U * Uᵀ) i i = 1
  rw [h,one_apply_eq]

theorem loose_band {U : Matrix V V ℝ} {e : V → ℝ} (h : FreeModes J U e)
    (i : V) (m : ℝ) : bandLoss U e 0 0 m i ≤ 2 := by
  have h1 (f : V → ℝ) := zero_cost m f (U i)
  rw [bandLoss]
  simp only [bare_row h.2.1,mul_one] at h1
  exact max_le (h1 _) (h1 _)

end Flow

theorem scaled_tail (hj : ∀ i j, J i j = J j i) (hd : 0 < d) (i : V) :
    d * tails d (fun s => qSq J i s/s) ≤ 2*kernelNorm J d i := by
  have hh := tails_abs (f := fun s => d*(qSq J i s/s)) hd
    ((qSq_div_int hj hd i).const_mul d) (qSq_int hj hd i) (by
      intro s hs
      have hn : 0 ≤ qSq J i s := sum_nonneg fun _ _ => sq_nonneg _
      have hp := hd.trans hs
      rw [abs_of_nonneg (by positivity),← mul_div_assoc,div_le_iff₀ hp,mul_comm]
      exact mul_le_mul_of_nonneg_left hs.le hn)
  rw [tails_scale,tails_qSq hj hd] at hh
  exact (le_abs_self _).trans hh

end Kondo
