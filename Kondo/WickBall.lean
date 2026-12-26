module

public import Kondo.WickAction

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

def Ball (r a : ℝ) (F : Family I V) := ∀ w, size (F w) ≤ a*r^w.length

variable {F G : Family I V}

theorem Ball.add (hf : Ball r a F) (hg : Ball r d G) : Ball r (a+d) (F+G) := by
  intro w
  rw [Pi.add_apply,add_mul]
  exact (size_add _ _).trans (add_le_add (hf w) (hg w))

theorem Ball.mono (hr : 0 ≤ r) (hf : Ball r a F) (h : a ≤ d) : Ball r d F :=
  fun w => (hf w).trans (by gcongr)

theorem Ball.scale (hf : Ball r a F) (t : ℝ) : Ball r (|t| * a) (t • F) := by
  intro w
  rw [Pi.smul_apply,mul_assoc]
  have he : size (t • F w) = |t| * size (F w) := by
    apply (sq_eq_sq₀ (nonneg _) (mul_nonneg (abs_nonneg _) (nonneg _))).mp
    simp [size_sq,mul_pow,Finset.mul_sum]
  rw [he]
  exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)

theorem Ball.act_bound {M : Matrix V V ℝ} (hf : Ball r a F) (hm : Cap M d) :
    Ball r (d*a) (act M F) := by
  intro w
  rw [act_apply,mul_assoc]
  exact (hm.2 _).trans (mul_le_mul_of_nonneg_left (hf _) hm.1)

theorem Ball.put_bound (l : Frame V C b) (hf : Ball r a F) (x : I) :
    Ball r ((b+r)*a) (l.put x F) := by
  intro w
  rw [put_apply]
  refine le_trans (size_add _ _) ?_
  have h1 := ((l.dc x).2 (F w)).trans (mul_le_mul_of_nonneg_left (hf w) l.pos)
  have h2 := (l.pc.2 _).trans (mul_le_mul_of_nonneg_left (hf (x::w)) zero_le_one)
  exact (add_le_add h1 h2).trans_eq (by rw [List.length_cons,pow_succ];ring)

end Frame

end Wick

end Kondo
