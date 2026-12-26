module

public import Kondo.WickGram
public import Kondo.WickSublist

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick

variable {I J D V : Type} {C : I → I → ℝ} {G H : List I → ℝ}
  {p : J → I} {a : J → ℝ} {K : J → J → ℝ} {W : List J}
  {r s b m t : ℝ}

open Fold

/-- For sorted words only the forward half of a pairing is needed. -/
structure Tri (V : Type) [Fintype V] (C : I → I → ℝ) (q : I → ℕ) (b : ℝ) where
  left : I → V → ℝ
  right : I → V → ℝ
  pos : 0 ≤ b
  eq : ∀ i j, q i ≤ q j → left i ⬝ᵥ right j = C i j
  rows : ∀ i, size (left i) ≤ b
  cols : ∀ j, size (right j) ≤ b

variable [Fintype V] {q : I → ℕ} (h : Tri V C q b)

def Tri.op (i : I) := field (h.left i) false + field (h.right i) true

theorem Tri.cap (i : I) : Cap (h.op i) (b+b) :=
  (field_cap (h.rows i) false).add (field_cap (h.cols i) true)

theorem Tri.swap (i j : I) (hij : q i ≤ q j) :
    field (h.left i) false * h.op j =
      C i j • (1 : Mat V) - h.op j * field (h.left i) false := by
  rw [op,mul_add,add_mul,field_same,← h.eq i j hij,← field_both]
  abel

def Tri.eval (A : List I) : Bits V → ℝ :=
  A.foldr (fun i v => h.op i *ᵥ v) (Pi.single (nullBits V) 1)

theorem Tri.cons (i : I) (A : List I) : h.eval (i::A) = h.op i *ᵥ h.eval A := rfl

theorem Tri.contract (i : I) (A : List I) (ha : ∀ j ∈ A, q i ≤ q j) :
    field (h.left i) false *ᵥ h.eval A = cut C i A h.eval := by
  induction A with
  | nil =>
    rw [cut_nil,eval,List.foldr_nil]
    exact field_zero _
  | cons j A ih =>
    simp only [List.forall_mem_cons] at ha
    rw [h.cons,mulVec_mulVec,h.swap i j ha.1,sub_mulVec,smul_mulVec,one_mulVec,
      ← mulVec_mulVec,ih ha.2,cut_cons]
    exact congrArg (_ - ·) (map_cut (Matrix.mulVecLin (h.op j)) C i A h.eval)

end Noise

end Kondo
