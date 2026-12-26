module

public import Kondo.TableGrid
public import Kondo.TableHistory

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {X V : Type} [Fintype V] {π : X → V} {τ : X → ℝ}
  {o : V → ℕ} {J : V → V → ℝ} {T : ℝ} {z : List X} {W : List (Field X)} {x : X}
  {E : Levels (oneBody J)} {L : X → X → ℝ}

def legPair (x : X) (a : Dir) (b : Bool) : List (Field X) :=
  [(true,x,flip (axis a) b),(false,x,b)]

def vertexMat (o : V → ℕ) (J : V → V → ℝ) (π : X → V) (τ : X → ℝ)
    (x : X) (a : Dir) (b : Bool) : Op V :=
  evalWord o J π τ (legPair x a b) * atSite (π x) (pauli (axis a))

def factorMat (o : V → ℕ) (J : V → V → ℝ) (π : X → V) (τ : X → ℝ)
    (G : X → Dir → ℝ) (φ : X → ℝ) (x : X) : Op V :=
  1 + (φ x • atSite (π x) (pauli (spinTag none)) +
    ∑ a, G x a • ∑ b, sg (axis a) b • vertexMat o J π τ x a b)

def backwards {Y : Type} [Fintype Y] [DecidableEq Y] (D : X → Matrix Y Y ℝ) (z : List X) :=
  (z.reverse.map D).prod

theorem backwards_cons {Y : Type} [Fintype Y] [DecidableEq Y] (D : X → Matrix Y Y ℝ) (x : X) (z : List X) :
    backwards D (x::z) = backwards D z * D x := by simp [backwards]

theorem eval_append (o : V → ℕ) (J : V → V → ℝ) (π : X → V) (τ : X → ℝ)
    (W Z : List (Field X)) :
    evalWord o J π τ (W++Z) = evalWord o J π τ W * evalWord o J π τ Z := by
  simp [evalWord,Wick.product]

variable (o : V → ℕ) (J : V → V → ℝ) (π : X → V) (τ : X → ℝ)
  (W : List (Field X)) (U : V → Mono) (x : X)

theorem eval_attach (m : Mark) :
    evalWord o J π τ W * packet (attach π x m U) =
      atSite (π x) (pauli (spinTag m)) * (evalWord o J π τ W * packet U) := by
  rw [evalWord,packet_attach,← mul_assoc,← mul_assoc,
    (neutral_prod o J (W.map (stamp π τ)) (π x) (spinTag m)).eq]

theorem eval_vertex (a : Dir) (b : Bool) :
    evalWord o J π τ (legPair x a b ++ W) * packet (attach π x (some a) U) =
      vertexMat o J π τ x a b * (evalWord o J π τ W * packet U) := by
  rw [eval_append,mul_assoc,eval_attach,vertexMat,mul_assoc]
  rfl

end Gas

end Kondo
