module

public import Kondo.WickNorm
public import Kondo.WickIdentity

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

def Estimate (G : List I → ℝ) (r a : ℝ) : Prop :=
  ∀ w, |G w| ≤ a * r^w.length

theorem ball_start (l : Frame V C b) (hg : Estimate G r a) :
    Ball r a (l.start G) := by
  intro w
  have h : size (l.start G w) = |G w| := by
    apply (sq_eq_sq₀ (nonneg _) (abs_nonneg _)).mp
    simp [start,size_sq,Pi.single_apply]
  exact h.trans_le (hg _)

theorem ball_evolve (l : Frame V C b) (hg : Estimate G r a)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hk : ∀ x, 2*b + fee K (b+r) x ≤ t) (A : List I) :
    Ball r (a*t^A.length) (l.evolve K G A) := by
  induction A with
  | nil => simpa only [evolve_nil,List.length_nil,pow_zero,mul_one] using l.ball_start hg
  | cons x A ih =>
    rw [evolve_cons,List.length_cons,pow_succ,← mul_assoc,mul_comm _ t]
    exact Ball.transfer_bound l hr (by positivity) (hk x) ih

theorem vacuum_bound (l : Frame V C b) (hf : Ball r a F) :
    |l.probe [] F| ≤ a := by
  have hv : |F [] l.vac| ≤ size (F []) := by
    apply le_of_sq_le_sq _ (nonneg _)
    rw [sq_abs,size_sq]
    exact single_le_sum (f := fun v => F [] v ^ 2) (fun v _ => sq_nonneg _) (mem_univ l.vac)
  exact hv.trans ((hf []).trans_eq (by simp))

theorem tighten (l : Frame V C b) (hs : Skew G) (he : Equation C K G)
    (hg : Estimate G r a) (hr : 0 ≤ r) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hk : ∀ x, 2*b + fee K (b+r) x ≤ t) : Estimate G t a := by
  intro A
  have hm := l.vacuum_bound _ (l.ball_evolve hg hr ha ht hk A)
  change |l.value K G A []| ≤ _ at hm
  rwa [l.identify hs he,List.append_nil,abs_mul,phase_abs,one_mul] at hm

end Frame

end Wick

end Kondo
