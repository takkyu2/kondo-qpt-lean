module

public import Kondo.GasVertex

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

/-- A real coefficient and a Pauli monomial at a localized spin. -/
structure Mono where
  coeff : ℝ
  tag : Tag

def Mono.one : Mono := ⟨1,0⟩
def Mono.left (p : Tag) (m : Mono) : Mono := ⟨cross p m.tag * m.coeff,p + m.tag⟩
def Mono.tr (m : Mono) : ℝ := if m.tag = 0 then m.coeff else 0

@[simp] theorem Mono.tr_one : Mono.one.tr = 1 := by simp [tr,one]

@[simp] theorem Mono.left_coeff (p : Tag) (m : Mono) :
    |(Mono.left p m).coeff| = |m.coeff| := by simp [left,abs_mul]

@[simp] theorem Mono.left_one (p : Tag) : Mono.left p Mono.one = ⟨1,p⟩ := by
  simp [left,one,cross]

theorem Mono.tr_le (m : Mono) : |m.tr| ≤ |m.coeff| := by
  unfold tr
  split
  · exact le_rfl
  simp

theorem Mono.tr_tag (m : Mono) (h : m.tr ≠ 0) : m.tag = 0 := by
  by_contra hn
  exact h (by simp [tr,hn])

variable {X V : Type} (π : X → V)

def attach (π : X → V) (x : X) (m : Mark) (U : V → Mono) : V → Mono :=
  Function.update U (π x) (Mono.left (spinTag m) (U (π x)))

def attachSlot (b : Config X Mark) (U : V → Mono) (x : X) : V → Mono :=
  match b x with
  | none => U
  | some m => attach π x m U

def collect (z : List X) (b : Config X Mark) (U : V → Mono) :=
  z.foldl (attachSlot π b) U

def emptyPacket (V : Type) : V → Mono := fun _ => Mono.one

variable [Fintype V]

def packetTrace (U : V → Mono) : ℝ := ∏ i, (U i).tr

def history (z : List X) (U : V → Mono) : Obs X :=
  fun b => packetTrace (collect π z b U)

end Gas

end Kondo
