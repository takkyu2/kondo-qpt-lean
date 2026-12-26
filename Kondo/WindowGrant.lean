module

public import Kondo.WindowPos

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Window

open Kondo.Cubic DOS Real Routes CWalk
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ} {u w f : Cube m → ℝ}

def stepSize : ℝ := 1/(2*10^12)
theorem step_pos : 0 < stepSize := by norm_num [stepSize]

theorem field_grant (hx : |x| ≤ 1) (hu : x < 1) (hy : 0 < y) (hy' : y ≤ 1+2.1*x) :
    ∃ s : ℝ, 0 < s ∧ s ≤ scale x ∧
      (y + 0.0523*s)^2 ≤ 2*s*charge x*(1-x) ∧ (0 ≤ x → s ≤ 37*y) := by
  obtain ⟨hl,hh⟩ := abs_le.mp hx
  have hh' := posScale hl hh
  let t := y/(1+2.1*x)
  have hv := hy.trans_le hy'
  have ht : 0 < t := div_pos hy hv
  have ht' : t ≤ 1 := by unfold t; rw [div_le_iff₀ hv,one_mul]; exact hy'
  have he : t*(1+2.1*x) = y := div_mul_cancel₀ _ hv.ne'
  refine ⟨t*scale x,mul_pos ht hh',mul_le_of_le_one_left hh'.le ht',?_,?_⟩
  · have hb : charge x * (1-x) = budget x := by
      rw [charge,ite_eq_right hu.ne,add_mul,mul_assoc,inv_mul_cancel₀ (sub_pos.mpr hu).ne',mul_one]
      rfl
    have hp := posProduct (by linarith only [hv] : -1/2 ≤ x) hh
    calc
      _ = t^2 * (1+2.1*x+0.0523*scale x)^2 := by rw [← he]; ring
      _ ≤ t * (1+2.1*x+0.0523*scale x)^2 :=
        mul_le_mul_of_nonneg_right (by nlinarith only [ht,ht']) (sq_nonneg _)
      _ ≤ t * (2*scale x*budget x) := mul_le_mul_of_nonneg_left (by linarith only [hp]) ht.le
      _ = _ := by rw [← hb]; ring
  · intro hn
    have hty : t ≤ y := by linarith only [he,mul_nonneg ht.le hn]
    exact le_trans (mul_le_mul_of_nonneg_left (scale_le hx) ht.le) (by linarith only [hty])

theorem small_fee {s : ℝ} (hx : |x| ≤ 1) (hu : x < 1) (hy : 0 < y)
    (hy' : y ≤ 1+2.1*x) (hg : y ≤ 240000000000*(1-x))
    (hs : 0 < s) (hb : s ≤ scale x) (hc : 0 ≤ x → s ≤ 37*y) :
    let u := stepSize*(y + 0.0523*s)/(1-x)
    0 ≤ u ∧ u ≤ 0.36 ∧ u*(1-x) ≤ 3/10^12 := by
  have hv := sub_pos.mpr hu
  have h₁ := hb.trans (scale_le hx)
  have h₂ : stepSize*(y + 0.0523*s) ≤ 3/10^12 := by
    unfold stepSize
    linarith only [hy',hu,h₁]
  dsimp only
  rw [div_mul_cancel₀ _ hv.ne']
  refine ⟨div_nonneg (mul_nonneg step_pos.le (by positivity)) hv.le,(div_le_iff₀ hv).mpr ?_,h₂⟩
  rcases le_total x 0 with h|h
  · linarith only [h,h₂]
  unfold stepSize
  linarith only [hg,hc h,hu]

end Window

end Kondo
