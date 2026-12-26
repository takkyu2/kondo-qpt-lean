module

public import Kondo.Dyadic

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

namespace Plane

variable {f F : Pt → ℝ} {R : ℕ} {K A B b : ℝ}

theorem Control.chain (h : Control f K) (hR : 0 < R) (x : Pt) (k : ℕ) :
    |smear R f x - smear (R * 2^k) f x| + 4*K/((R * 2^k : ℕ):ℝ) ≤ 4*K/R := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← mul_assoc,mul_two]
    let r := R * 2^k
    have hp : 0 < r := by unfold r; positivity
    have he : 2*K/(r:ℝ) + 4*K/((r+r:ℕ):ℝ) = 4*K/(r:ℝ) := by
      have hr : (0:ℝ) < r := by exact_mod_cast hp
      push_cast
      field_simp
      ring
    have ht := h.double_error hp x
    rw [abs_sub_comm] at ht
    have hh := abs_sub_le (smear R f x) (smear r f x) (smear (r+r) f x)
    change |smear R f x - smear (r+r) f x| + 4*K/((r+r:ℕ):ℝ) ≤ 4*K/R
    change |smear R f x - smear r f x| + 4*K/(r:ℝ) ≤ 4*K/R at ih
    linarith

theorem to_infty (hR : 0 < R) : Tendsto (fun k : ℕ => R * 2^k) atTop atTop := by
  apply StrictMono.tendsto_atTop
  apply strictMono_nat_of_lt_succ
  intro n
  rw [pow_succ,← mul_assoc,mul_two]
  exact lt_add_of_pos_right _ (by positivity)

theorem Control.approx (h : Control f K) (hR : 0 < R) (x : Pt)
    (hf : ∀ y, |F y - f y| ≤ A)
    (hb : Tendsto (fun n => smear n F x) atTop (𝓝 b)) :
    |smear R F x - b| ≤ 4*K/R + 2*A := by
  have ht := ((hb.comp (to_infty hR)).const_sub (smear R F x)).abs
  apply le_of_tendsto ht
  apply Eventually.of_forall
  intro k
  have hs := h.chain hR x k
  have hk := h.1
  have hr : 0 ≤ 4*K/((R * 2^k:ℕ):ℝ) := by positivity
  have hm := smooth_diff hR hf x
  have hn := smooth_diff (by positivity : 0 < R * 2^k) hf x
  have hh := abs_sub_le (smear R F x) (smear R f x) (smear (R * 2^k) F x)
  have hy := abs_sub_le (smear R f x) (smear (R * 2^k) f x) (smear (R * 2^k) F x)
  rw [abs_sub_comm] at hn
  simp only [Function.comp_apply]
  linarith

theorem shift_limit (hu : ∀ y, |F y| ≤ B)
    (hb : Tendsto (fun n => smear n F 0) atTop (𝓝 b)) (x : Pt) :
    Tendsto (fun n => smear n F x) atTop (𝓝 b) := by
  simpa only [sub_add_cancel,zero_add] using (shift_vanish hu x).add hb

/-- Uniform in the separation, with no small-coupling limit. -/
theorem Control.uniform (h : Control f K) (hu : ∀ y, |F y| ≤ B)
    (hf : ∀ y, |F y - f y| ≤ A)
    (hb : Tendsto (fun n => smear n F 0) atTop (𝓝 b)) (hR : 0 < R) (x : Pt) :
    |smear R F x - b| ≤ 4*K/R + 2*A :=
  h.approx hR x hf (shift_limit hu hb x)

end Plane

end Kondo
