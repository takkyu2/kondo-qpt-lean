module

public import Kondo.GapAngle

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

variable {N : ℕ} [NeZero N]

abbrev Wings (N : ℕ) := Fin (N/3+1) ⊕ Fin (N/6+1)

def wing (i : ZMod N) : Wings N :=
  if h : 3*arc i ≤ N then
    Sum.inl ⟨N/3-arc i, by omega⟩
  else
    Sum.inr ⟨arc i-(N/3+1), by
      have hh : 2*arc i ≤ N := arc_half i
      omega⟩

def wingPos (N : ℕ) (k : Wings N) : ℕ :=
  k.elim (fun n => N/3-n.val) (fun n => n.val + (N/3+1))

theorem wing_inv (i : ZMod N) : wingPos N (wing i) = arc i := by
  unfold wing wingPos
  split
  · simp only [Sum.elim_inl]
    omega
  simp only [Sum.elim_inr]
  omega

theorem wing_inj : Function.Injective (fun i : ZMod N => (wing i,halfMark i)) := by
  intro i j h
  have he : wing i = wing j := congrArg Prod.fst h
  exact arc_inj (by rw [← wing_inv i,he,wing_inv]) (congrArg Prod.snd h)

def chargeWing (N : ℕ) (s : ℝ) (k : Wings N) : ℝ :=
  k.elim (fun n => profile s (3*(n.val:ℝ)/N)+0.05) (fun n => profile s (3*(n.val:ℝ)/N)+0.52)

theorem wing_bound (hs : 0 < s) (i : ZMod N) :
    1/gapD s ‖1+root i‖ ≤ chargeWing N s (wing i) := by
  unfold chargeWing wing
  split
  · exact gap_left hs i ‹_›
  exact gap_right hs i (by omega)

def wingCost (N M : ℕ) (s a : ℝ) :=
  (∑ k ∈ range (M+1), profile s (3*(k:ℝ)/N)) + ((M:ℝ)+1)*a

theorem gap_sum (N : ℕ) [NeZero N] (hs : 0 < s) :
    (∑ i : ZMod N, 1/gapD s ‖1+root i‖) ≤
      2*(wingCost N (N/3) s 0.05 + wingCost N (N/6) s 0.52) := by
  refine (sum_le_sum fun i _ => wing_bound hs i).trans ?_
  have h0 : ∀ k : Wings N × Bool, 0 ≤ chargeWing N s k.1 := by
    rintro ⟨k,b⟩
    cases k <;> simp only [chargeWing,Sum.elim_inl,Sum.elim_inr] <;>
      exact add_nonneg (profile_pos hs _).le (by norm_num)
  refine (inj_sum wing_inj _ h0).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum]
  rw [Fintype.sum_sum_type]
  simp only [wingCost,← Fin.sum_univ_eq_sum_range,chargeWing,Sum.elim_inl,Sum.elim_inr,
    sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end DOS

end Kondo
