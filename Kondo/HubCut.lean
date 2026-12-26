module

public import Kondo.HubOdd

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L K : X → X → ℝ} {u r e m a T : ℝ} {s : Spins π} {S : Finset V}
  {f : Obs X} {W A : List (Field X)} {v : View J F L} {c : Rates X V}
  {q o t : Bool} {x y : X} {B : Series X}

variable {I : Type} {C : I → I → ℝ} {G : List I → ℝ} {z : I}
  {Y : List I} {b : ℝ}

theorem abs_cut (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : ∀ y ∈ Y, |C z y| ≤ a)
    (hi : ∀ w : List I, w.length + 1 = Y.length → |G w| ≤ b) :
    |cut C z Y G| ≤ Y.length * a * b := by
  induction Y generalizing G with
  | nil => simp
  | cons y Y ih =>
    simp only [List.forall_mem_cons] at hc
    rw [cut_cons,smul_eq_mul]
    apply (abs_sub _ _).trans
    have hp := ih hc.2 (G := fun w => G (y::w)) (fun w hw => hi (y::w) (by simp [hw]))
    have hq := mul_le_mul hc.1 (hi Y rfl) (abs_nonneg _) ha
    rw [abs_mul,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [hp,hq]

theorem Stage.hit (h : Stage c π r u v) (o : Bool) (x : X) (t : Bool) (z : Field X) :
    |kernel (F-L) (o,x,t) z| ≤ c.H x z.2.1 := by
  obtain ⟨p,y,b⟩ := z
  have hf : |(F-L) x y| ≤ c.H x y := h.high false x y
  have ht : |(F-L) y x| ≤ c.H x y := h.high true x y
  simp only [kernel,pairing,diagonalSpin]
  split_ifs <;> first | simpa using h.H0 x y | exact hf | simpa only [abs_neg] using ht

def localWord (y : X) (A : List (Field X)) :=
  (∀ z ∈ A, z.2.1 = y) ∧ A.length ≤ 3 ∧ (-1:ℝ)^A.length = -1

theorem Ready.contraction (h : Ready c π r u v) (hm : 1 ≤ m)
    (hu : Bounded v s r e m) (q : Bool) (hf : Good s S f) (hw : (-1:ℝ)^W.length = e)
    (o : Bool) (x : X) (t : Bool) (hA : localWord y A) :
    |cut (kernel (F-L)) (o,x,t) A (read v q f W)| ≤
      m*r^W.length*vol S * (432*c.H x y) := by
  have hr := h.pos
  have hh := h.H0 x y
  have hv := vol_pos S
  have hm' := zero_le_one.trans hm
  refine (abs_cut hh (show 0 ≤ m*r^W.length*vol S*12^2 by positivity)
    (fun z hz => (h.hit o x t z).trans_eq (by rw [hA.1 z hz])) (fun U hU => ?_)).trans ?_
  · have hd := hA.2.2
    rw [← hU,pow_succ,mul_neg_one,neg_inj] at hd
    refine (h.even hm hu q hf hw hd).trans ?_
    have hl := hA.2.1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hi : (A.length:ℝ) ≤ 3 := by exact_mod_cast hA.2.1
  linarith only [mul_le_mul_of_nonneg_right hi
    (show 0 ≤ m*r^W.length*vol S*c.H x y by positivity)]

end Gas.Hub

end Kondo
