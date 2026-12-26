module

public import Kondo.WickTight
public import Kondo.WickGram

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I V D : Type} [Fintype I] [Fintype V] [Fintype D]
  {C : I → I → ℝ} {b r a : ℝ} {G : D → List I → ℝ}
theorem System.close (h : System C G b r) (l : Frame V C b)
    (hs : ∀ q, Skew (G q)) (hr : 0 < r) (hb : 2*b ≤ r/4)
    (h0 : ∀ q, |G q []| ≤ 1) (q : D) (w : List I) : |G q w| ≤ r^w.length := by
  choose c hc hg using fun d => (hs d).finite hr
  let m := ∑ d, c d
  have hm : 0 ≤ m := sum_nonneg fun d _ => hc d
  have hh (n : ℕ) : ∀ d, Frame.Estimate (G d) r (1 + m*(1/2)^n) := by
    induction n with
    | zero =>
      intro d W
      rw [pow_zero,mul_one]
      refine (hg d W).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact (single_le_sum (f := c) (fun i _ => hc i) (mem_univ d)).trans
        (le_add_of_nonneg_left zero_le_one)
    | succ n ih =>
      rw [pow_succ,← mul_assoc,← div_eq_mul_one_div]
      exact h.improve l hs hr.le hb h0 (by positivity) ih
  have ht : Tendsto (fun n : ℕ => 1 + m*(1/2)^n) atTop (𝓝 (1:ℝ)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul m |>.const_add 1
  simpa only [one_mul] using ge_of_tendsto (ht.mul_const (r^w.length))
    (Eventually.of_forall fun n => hh n q w)

/-- A simultaneous bound with no dependence on the number of coupled components. -/
theorem Gram.coupled (l : Gram V C b) (hs : ∀ q, Skew (G q))
    (hr : 0 < r) (hb : 2*b ≤ r/4) (h0 : ∀ q, |G q []| ≤ 1)
    (h : Small C G b r) (q : D) (w : List I) : |G q w| ≤ r^w.length := by
  obtain ⟨k⟩ := h.system hs l.pos hr
  exact k.close l.frame hs hr hb h0 q w

end Wick

end Kondo
