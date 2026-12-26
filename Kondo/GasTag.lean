module

public import Kondo.GasConfig

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

open Kondo.Wick

variable {X P I M : Type}

/-- Real Pauli products, with the sign separated from the two bits.
The order of the three directions is X, XZ, Z. -/
abbrev Tag := Fin 2 × Fin 2
abbrev Dir := Fin 3
abbrev Mark := Option Dir
abbrev Vertex := Option (Dir × Bool)

def axis (a : Dir) : Tag := ![(1,0),(1,1),(0,1)] a
def spinTag : Mark → Tag
  | none => (0,1)
  | some a => axis a

def flip (p : Tag) (s : Bool) := if p.1 = 1 then !s else s
def sg (p : Tag) (s : Bool) : ℝ := if p.2 = 1 ∧ s = true then -1 else 1
def cross (p q : Tag) : ℝ := if p.2 = 1 ∧ q.1 = 1 then -1 else 1

theorem axis_ne (a : Dir) : axis a ≠ 0 := by fin_cases a <;> decide
theorem spinTag_ne (p : Mark) : spinTag p ≠ 0 := by
  cases p with
  | none => decide
  | some a => exact axis_ne a

theorem tag_self (p : Tag) : p+p = 0 := by
  obtain ⟨a,b⟩ := p
  fin_cases a <;> fin_cases b <;> decide

@[simp] theorem sg_abs (p : Tag) (s : Bool) : |sg p s| = 1 := by
  unfold sg; split <;> simp

@[simp] theorem cross_abs (p q : Tag) : |cross p q| = 1 := by
  unfold cross; split <;> simp

theorem flip_twice (p : Tag) (s : Bool) : flip p (flip p s) = s := by
  simp [flip]; split <;> simp

theorem flip_add (p q : Tag) (s : Bool) : flip (p+q) s = flip p (flip q s) := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  simp only [flip,Prod.fst_add]
  fin_cases a <;> fin_cases c <;> simp

theorem sg_add (p q : Tag) (s : Bool) :
    sg p (flip q s) * sg q s = cross p q * sg (p+q) s := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  simp only [sg,flip,cross,Prod.snd_add]
  fin_cases b <;> fin_cases c <;> fin_cases d <;> cases s <;> norm_num

theorem sg_trace (p : Tag) :
    (∑ s : Bool, if s = flip p s then sg p s else 0) = if p = 0 then 2 else 0 := by
  obtain ⟨a,b⟩ := p
  fin_cases a <;> fin_cases b <;> norm_num [Fintype.sum_bool,sg,flip]

end Gas

end Kondo
