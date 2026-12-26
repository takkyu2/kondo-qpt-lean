module

public import Kondo.OddFold

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

variable {m : ℕ}

def binCode (i : Period m) : Fin (m+2) × Bool × Fin 2 :=
  (⟨bin i,bin_lt i⟩,halfMark (shifted i),(freqCode (by decide : 0 < 2) i).2.2)

theorem binCode_inj : Function.Injective (binCode (m := m)) := by
  intro i j h
  have hb : bin i = bin j := congrArg (fun k => k.1.val) h
  have hf : shifted i = shifted j :=
    arc_inj (by rw [bin_arc,bin_arc,hb]) (congrArg (fun k => k.2.1) h)
  have hd : ((2:ℕ):Period m) * i = ((2:ℕ):Period m) * j := add_right_cancel hf
  apply freqCode_inj (by decide : 0 < 2)
  have hx : (freqCode (by decide : 0 < 2) i).2.2 = (freqCode (by decide : 0 < 2) j).2.2 :=
    congrArg (fun k => k.2.2) h
  exact Prod.ext (Fin.ext (congrArg arc hd)) (Prod.ext (congrArg halfMark hd) hx)

theorem bin_sum (m : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ i : Period m, f (bin i)) ≤ 4 * ∑ j ∈ range (m+2), f j := by
  have he := inj_sum (binCode_inj (m := m)) (fun k => f k.1.val) (fun k => hf _)
  refine he.trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range,Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  simp

end DOS

end Kondo
