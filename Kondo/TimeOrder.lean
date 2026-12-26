module

public import Kondo.TimeSign
public import Kondo.TimeDeriv

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Pulse Kondo.Flow MeasureTheory

variable {T : Type} [DecidableEq T] {o : T → ℕ} {S R : Finset T} {i : T}
variable {V : Type} [Fintype V] {C D : T → ℝ → Op V} {X : Op V}

/-- Fermionic time ordering on a finite set. The first time runs from s up to 1. -/
def ordered (o : T → ℕ) (C : T → ℝ → Op V) (S : Finset T) : ℝ → Op V :=
  (measure (fun R : Finset T => R.card)).wf.fix (C := fun _ => ℝ → Op V)
    (fun R recu s => if R = ∅ then 1 else
      ∫ x in s..1, ∑ i ∈ R.attach, lead o R i.val •
        (C i.val x * recu (R.erase i.val) (card_erase_lt_of_mem i.property) x)) S

def flux (o : T → ℕ) (C : T → ℝ → Op V) (S : Finset T) (s : ℝ) :=
  ∑ i ∈ S, lead o S i • (C i s * ordered o C (S.erase i) s)

theorem ordered_eq (o : T → ℕ) (C : T → ℝ → Op V) (S : Finset T) (s : ℝ) :
    ordered o C S s = if S = ∅ then 1 else ∫ x in s..1, flux o C S x := by
  unfold flux
  simp_rw [← Finset.sum_attach S]
  unfold ordered
  rw [WellFounded.fix_eq]

@[simp] theorem ordered_empty (o : T → ℕ) (C : T → ℝ → Op V) (s : ℝ) :
    ordered o C ∅ s = 1 := by rw [ordered_eq,ite_eq_left rfl]

@[simp] theorem ordered_end (o : T → ℕ) (C : T → ℝ → Op V) (S : Finset T) :
    ordered o C S 1 = if S = ∅ then 1 else 0 := by rw [ordered_eq]; simp

theorem ordered_deriv (h : ∀ i, Continuous (C i)) (o : T → ℕ) (S : Finset T) :
    ∀ s, HasDerivAt (ordered o C S) (-flux o C S s) s := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro s
    by_cases he : S = ∅
    · subst S
      simpa [flux,show ordered o C ∅ = fun _ => 1 from funext (ordered_empty o C)]
        using! hasDerivAt_const s (1 : Op V)
    have hc : Continuous (flux o C S) := by
      exact continuous_finsetSum _ fun i hi =>
        (continuous_const (y := lead o S i)).smul ((h i).mul (continuous_iff_continuousAt.mpr
          fun x => (ih _ (erase_ssubset hi) x).continuousAt))
    have hF : ordered o C S = fun t => ∫ x in t..1, flux o C S x := by
      funext t
      rw [ordered_eq,ite_eq_right he]
    rw [hF]
    exact tail_deriv hc s

theorem ordered_cont (h : ∀ i, Continuous (C i)) (o : T → ℕ) (S : Finset T) :
    Continuous (ordered o C S) :=
  continuous_iff_continuousAt.mpr fun x => (ordered_deriv h o S x).continuousAt

end Polymer

end Kondo
