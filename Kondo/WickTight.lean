module

public import Kondo.WickValue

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

namespace System

open Kondo.Wick.Frame

variable (h : System C G b r) (l : Frame V C b)

theorem ball_step {F : Bundle I V D}
    (hr : 0 ≤ r) (hb : 2*b ≤ r/4) (ha : 0 ≤ a)
    (hf : ∀ q, Ball r a (F q)) (q : D) (x : I) :
    Ball r (r/2*a) (h.step l x F q) := by
  have hc : Ball r ((∑ i, |h.k q x i| * (b+r)^i.2.val.length)*a)
      (∑ i, h.k q x i • l.push i.2.val (F i.1)) := by
    rw [Finset.sum_mul]
    apply Ball.sum_bound
    intro i _
    rw [mul_assoc]
    exact ((hf i.1).push_bound l _).scale _
  rw [step_at]
  refine Ball.mono hr ((((hf q).act_bound (l.dc x)).add
    ((hf q).act_bound (l.bc x))).add hc) ?_
  linarith only [mul_le_mul_of_nonneg_right hb ha,mul_le_mul_of_nonneg_right (h.cost q x) ha]

theorem ball_run (hr : 0 ≤ r) (hb : 2*b ≤ r/4) (ha : 0 ≤ a)
    (hf : ∀ q, Estimate (G q) r a) (A : List I) (q : D) :
    Ball r (a*(r/2)^A.length) (h.run l A q) := by
  induction A generalizing q with
  | nil => simpa only [run_nil,List.length_nil,pow_zero,mul_one] using l.ball_start (hf q)
  | cons x A ih =>
    rw [run_cons,List.length_cons,pow_succ,← mul_assoc,mul_comm _ (r/2)]
    exact h.ball_step l hr hb (by positivity) ih q x

include h l in
theorem improve (hs : ∀ q, Skew (G q)) (hr : 0 ≤ r) (hb : 2*b ≤ r/4)
    (h0 : ∀ q, |G q []| ≤ 1) (ha : 0 ≤ a)
    (hf : ∀ q, Estimate (G q) r (1+a)) (q : D) : Estimate (G q) r (1+a/2) := by
  rintro (_|⟨x,w⟩)
  · rw [List.length_nil,pow_zero,mul_one]
    exact (h0 q).trans (by linarith)
  have hm := l.vacuum_bound _ (h.ball_run l hr hb (by positivity) hf (x::w) q)
  change |h.value l q (x::w) []| ≤ _ at hm
  rw [h.identify l hs,List.append_nil,abs_mul,phase_abs,one_mul] at hm
  refine hm.trans ?_
  rw [List.length_cons,pow_succ,pow_succ]
  calc
    _ ≤ (1+a) * (r^w.length * (r/2)) := by gcongr; linarith
    _ ≤ _ := by linarith only [show 0 ≤ r^w.length * r by positivity]

end System

end Wick

end Kondo
