module

public import Kondo.CeilRemove

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

open Kondo.Wick

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L : X → X → ℝ} {r d e a m T : ℝ} {s : Spins π} {S R B : Finset V}
  {f : Obs X} {p : Tag} {W : List (Field X)} {i : V} {t : V → ℝ}
  {v : View J F L}

variable {c : Rates X V}

def Bounded (v : View J F L) (s : Spins π) (r e m : ℝ) :=
  ∀ q {S f W}, Good s S f → (-1:ℝ)^W.length = e →
    |v.base q f W| ≤ m*r^W.length * vol S

def Seed (v : View J F L) (s : Spins π) (r e : ℝ) :=
  ∀ q {f W}, Good s ∅ f → (-1:ℝ)^W.length = e → |v.base q f W| ≤ r^W.length

theorem first_bound (v : View J F L) (s : Spins π) (hr : 0 < r) (e : ℝ) :
    ∃ m : ℝ, 0 ≤ m ∧ Bounded v s r e m := by
  obtain ⟨m,hm,hb⟩ := v.rough hr
  refine ⟨m,hm,?_⟩
  intro q S f W hf _
  exact (hb q f hf.norm W).trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)))

theorem Bounded.two (h : Bounded v s r e m)
    (hw : (-1:ℝ)^W.length = e) (q : Bool) (hf : Good s S f) (z z' : Field X) :
    |v.base q f (z::z'::W)| ≤ m*r^W.length*r^2 * vol S := by
  have he : (-1:ℝ)^(z::z'::W).length = e := by
    rw [List.length_cons,List.length_cons,pow_succ,pow_succ,hw]; ring
  refine (h q hf he).trans_eq ?_
  simp only [List.length_cons,pow_succ]
  ring

def Control (v : View J F L) (s : Spins π) (r e : ℝ) :=
  ∀ m : ℝ, 1 ≤ m → Bounded v s r e m → ∀ q W, (-1:ℝ)^W.length = e →
    OpenCost v s (m*r^W.length) r q W

theorem Fits.exact_control (h : Fits c π r v) (hx : v.r.Exact) : Control v s r e := by
  intro m hm hu q W hw S f hf x y p
  have hr := h.pos
  have hm' : 0 ≤ m := by linarith
  rw [View.pair_eq _ _ _ _ _ _ _ hx,add_assoc,add_sub_cancel_right]
  exact h.closed_leg hx q (by positivity) hf (fun hg => hu.two hw q hg) x y p

theorem Fits.improve (h : Fits c π r v) (hc : Control v s r e) (h0 : Seed v s r e)
    (hu : Bounded v s r e (m+1)) (hm : 0 ≤ m) :
    Bounded v s r e (m/2+1) := by
  intro q S f W hf hw
  have hr := h.pos
  by_cases he : S = ∅
  · subst S
    refine (h0 q hf hw).trans ?_
    simp only [vol,card_empty,pow_zero,mul_one]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  have hh := h.unmarked q (by positivity : 0 ≤ (m+1) * r^W.length) hf hi
    (fun q {_ _} hg => hu q hg hw) (hc _ (by linarith) hu q W hw)
  have hv := vol_pos S
  exact hh.trans (by linarith only [show 0 ≤ r^W.length * vol S by positivity])

theorem Fits.bound (h : Fits c π r v) (hc : Control v s r e) (h0 : Seed v s r e) : Bounded v s r e 1 := by
  obtain ⟨a,ha,hb⟩ := first_bound v s h.pos e
  have hr := h.pos
  have hh (n : ℕ) : Bounded v s r e (a*(1/2)^n+1) := by
    induction n with
    | zero =>
      intro q S f W hf hw
      have hv := vol_pos S
      refine (hb q hf hw).trans ?_
      rw [pow_zero,mul_one]
      gcongr;linarith
    | succ n ih =>
      rw [pow_succ,← mul_assoc,← div_eq_mul_one_div]
      exact h.improve hc h0 ih (by positivity)
  have ht : Tendsto (fun n : ℕ => a*(1/2)^n+1) atTop (𝓝 (1:ℝ)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul a |>.add_const 1
  intro q S f W hf hw
  exact ge_of_tendsto ((ht.mul_const _).mul_const _) (Eventually.of_forall fun n => hh n q hf hw)

end Gas

end Kondo
