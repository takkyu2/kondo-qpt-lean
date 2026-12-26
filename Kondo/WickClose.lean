module

public import Kondo.WickGrow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I V : Type} [Fintype V] {C : I → I → ℝ}
  {b d r a t : ℝ} {x y : I} {A B W : List I} {G : List I → ℝ}

namespace Frame

variable (l : Frame V C b) (F : Family I V)

variable {K : Source I}

theorem improve (l : Frame V C b) (hs : Skew G) (he : Equation C K G)
    (hr : 0 ≤ r) (hk : ∀ x, 2*b + fee K (b+r) x ≤ r/2)
    (ha : 0 ≤ a) (hg : Estimate G r (|G []|+a)) :
    Estimate G r (|G []|+a/2) := by
  intro w
  cases w with
  | nil => simp; positivity
  | cons y w =>
    refine (l.tighten hs he hg hr (by positivity) (by positivity) hk (y::w)).trans ?_
    rw [List.length_cons,pow_succ,pow_succ]
    calc
      _ ≤ (|G []|+a) * (r^w.length * (r/2)) := by
        gcongr
        linarith
      _ ≤ _ := by
        linarith only [show 0 ≤ |G []| * r^w.length * r by positivity]

theorem uniform (l : Frame V C b) (hs : Skew G) (he : Equation C K G)
    (hr : 0 ≤ r) (hk : ∀ x, 2*b + fee K (b+r) x ≤ r/2)
    (ha : 0 ≤ a) (hg : Estimate G r a) :
    Estimate G r |G []| := by
  have hh (n : ℕ) : Estimate G r (|G []|+a*(1/2)^n) := by
    induction n with
    | zero =>
      intro w
      rw [pow_zero,mul_one]
      exact (hg _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _))
        (by positivity))
    | succ n ih =>
      rw [pow_succ,← mul_assoc,← div_eq_mul_one_div]
      exact l.improve hs he hr hk (by positivity) ih
  have ht : Tendsto (fun n : ℕ => |G []|+a*(1/2)^n) atTop (𝓝 |G []|) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul a |>.const_add |G []|
  exact fun w => ge_of_tendsto (ht.mul_const _) (Eventually.of_forall fun n => hh n w)

end Frame

end Wick

end Kondo
