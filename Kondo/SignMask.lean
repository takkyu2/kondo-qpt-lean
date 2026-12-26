module

public import Kondo.SignJump
public import Kondo.Balance
public import Kondo.HalfC

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace SpinSign

open Choi Fold Sectors

variable {V S I : Type} [Fintype V] [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
  {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u T x : ℝ}

abbrev Count (V : Type) [Fintype V] := Fin (Fintype.card V + 1)

def index (a : Bits V) : Count V := ⟨Fold.count a,Nat.lt_succ_of_le (count_bounds a)⟩

def sector (p : Count V) : Mat V :=
  diagonal fun a => if index a = p then 1 else 0

theorem sectors (V : Type) [Fintype V] : (∑ p : Count V, sector p) = 1 := by
  ext a b
  by_cases ht : a = b <;> simp [sector,Matrix.one_apply,ht]

def mask (V : Type) [Fintype V] : Duo (Bits V) :=
  ∑ p : Count V, sector p ⊗ₖ sector p

theorem mask_good (V : Type) [Fintype V] : Choi.Good (fun _ _ : Unit => mask V) :=
  Choi.Good.sum (A := fun p (_ _ : Unit) => sector p ⊗ₖ sector p)
    univ fun p => Choi.single (fun _ : Unit => sector p)

theorem mask_entry (V : Type) [Fintype V] :
    mask V = diagonal (fun z : Electron V => if index z.1 = index z.2 then 1 else 0) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases ha : a = c <;> by_cases hb : b = d <;>
    simp [mask,Matrix.sum_apply,kroneckerMap_apply,sector,ha,hb,eq_comm]

theorem net_index (s a b : Bits V) : net (Fold.unpack s a b) = 0 ↔ index a = index b := by
  have hi : net (Fold.unpack s a b) = (Fold.count a : ℝ) - Fold.count b := by
    rw [net,count_cast,count_cast,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold Fold.unpack
    cases s i <;> cases a i <;> cases b i <;>
      norm_num [basis,charge,E,num,Matrix.single_apply]
  rw [hi,sub_eq_zero,Nat.cast_inj,Fin.ext_iff]
  rfl


end SpinSign

end Kondo
