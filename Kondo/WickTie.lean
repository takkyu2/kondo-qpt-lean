module

public import Kondo.WickPhysical
public import Kondo.CutFermi

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  (E : Levels (oneBody J)) {T : ℝ}

/-- Ties between different sites need no convention. -/
def InOrder (x y : Leg V) :=
  Before x y ∨ (x.2.1 = y.2.1 ∧ x.2.2.1 ≠ y.2.2.1)

theorem tie_pair (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (T : ℝ) (a : ℝ) (i j : V) (h : i ≠ j) (s t : Bool) :
    anti (chargeLine E o T (false,a,i,s)) (timed o J (true,a,j,t)) =
      pairing (green E T) (false,a,i,s) (true,a,j,t) • 1 := by
  have ha := kinetic_trans o J hj
  have he (k : V) := (orient_line (band_line E ho hj k s) ha false).anti_move ha
    (orient_car E ho k j s t false true) a
  simp only [chargeLine,timed,anti,Finset.sum_mul,Finset.mul_sum,← sum_add_distrib,
    smul_mul_assoc,mul_smul_comm,← smul_add]
  simp only [anti] at he
  simp_rw [he,smul_smul,← Finset.sum_smul]
  congr 1
  by_cases hs : s = t
  · have hz := congrArg (fun M : Matrix V V ℝ => M i j) E.right
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,ite_eq_right h] at hz
    simp [pairing,green,hs,freq,neg_mul,Real.exp_neg,fermi_reflect]
    rw [← zero_add (-_),← hz,← sum_neg_distrib,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    field_simp
    ring
  simp [pairing,green,hs]

theorem ordered_charge (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (T : ℝ) {x y : Leg V} (h : InOrder x y) :
    anti (chargeLine E o T x) (timed o J y) = pairing (green E T) x y • 1 := by
  by_cases he : Before x y
  · exact charge_pair E ho hj T he
  obtain ⟨p,a,i,s⟩ := x
  obtain ⟨q,b,j,t⟩ := y
  obtain ⟨rfl,hij⟩ : a = b ∧ i ≠ j := h.resolve_left he
  cases p <;> cases q <;> simp [Before] at he
  exact tie_pair E ho hj T a i j hij s t

end Wick

end Kondo
