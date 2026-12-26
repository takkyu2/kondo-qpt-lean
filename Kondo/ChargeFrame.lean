module

public import Kondo.Overlap

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I : Pattern V}
  {A B : Op V} {Y Z : Atom} {η : V → ℝ}


def chargeUnit : Bool → Bool → Atom
  | false, false => E 4 4 + E 5 5
  | true, true => E 6 6 + E 7 7
  | true, false => pairUp
  | false, true => pairUpᵀ

def etaFrame : Frame Bool where
  e := chargeUnit
  mult a b c d := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp +decide [chargeUnit,pairUp,add_mul,mul_add,E_mul]
  trans a b := by cases a <;> cases b <;> simp [chargeUnit]

def revFrame : Frame Bool where
  e a b := etaFrame.e (!a) (!b)
  mult a b c d := by simp [Frame.mult]
  trans a b := etaFrame.trans _ _

theorem rev_support : revFrame.support = charge * charge := by
  simp [Frame.support,revFrame,etaFrame,chargeUnit,charge_square]
  abel

def etaCap (i j : V) : Op V := etaFrame.cap revFrame i j

theorem eta_expand (i j : V) :
    etaCap i j = duo i j (E 6 6 + E 7 7) (E 4 4 + E 5 5) +
      duo i j pairUp pairUpᵀ + (duo i j pairUpᵀ pairUp +
      duo i j (E 4 4 + E 5 5) (E 6 6 + E 7 7)) := by
  simp [etaCap,Frame.cap,etaFrame,revFrame,chargeUnit]

theorem eta_identity (i j : V) :
    (2:ℝ) • etaCap i j = Q i * Q j - atSite i charge * atSite j charge +
    (2:ℝ) • (atSite i pairUp * atSite j pairUpᵀ + atSite i pairUpᵀ * atSite j pairUp) := by
  rw [eta_expand,Q,Q,charge_square]
  simp only [charge,duo,lift_add,lift_sub,mul_add,add_mul,mul_sub,sub_mul]
  module

theorem eta_cap_swap (h : i ≠ j) : etaCap i j = etaCap j i := by
  rw [eta_expand,eta_expand]
  simp only [duo_flip h]
  abel

theorem eta_cap_trace (h : i ≠ j) : trace (etaCap i j) = 8 * numOutside i j := by
  rw [eta_expand]
  simp +decide [trace_add,duo_trace h,E_trace,pairUp]
  ring

theorem eta_cap_trans (h : i ≠ j) : (etaCap i j)ᵀ = etaCap i j :=
  etaFrame.cap_trans revFrame h

theorem eta_cap_square (h : i ≠ j) : etaCap i j * etaCap i j = (2:ℝ) • etaCap i j := by
  simpa [etaCap] using etaFrame.cap_square revFrame h

theorem eta_many (s : Finset V) (hn : i ∉ s)
    (ha : ∀ j ∈ s, Q j * A = A) :
    ∑ j ∈ s, quad A (etaCap i j) ≤ ((s.card:ℝ)+1) * vacNorm A^2 := by
  have he := etaFrame.many revFrame s hn (A := A) (by simpa [rev_support,Q] using ha)
  rw [Fintype.card_bool,Nat.cast_ofNat,show (2:ℝ) + s.card - 1 = s.card+1 by ring] at he
  exact he

end Kondo
