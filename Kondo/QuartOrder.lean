module

public import Kondo.QuartVanish

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype V] {π : X → V} {τ : X → ℝ}
  {o : V → ℕ} {J : V → V → ℝ} {T : ℝ} {z : List X} {W : List (Field X)} {x : X}
  {E : Levels (oneBody J)} {L : X → X → ℝ}
variable {G : X → Dir → ℝ} {φ : X → ℝ} {U : V → Mono} {u : ℝ}

omit [Fintype V] in
theorem ordered_four (h : Ordered π τ (x::z) W) (hz : (x::z).Pairwise (earlier π τ)) :
    Ordered π τ z (quartet x ++ W) where
  even := by
    rw [List.length_append,pow_add,h.even]
    norm_num [quartet]
  order := by
    have hb (o b : Bool) : ∀ e ∈ W.map (stamp π τ), Wick.InOrder (stamp π τ (o,x,b)) e := by
      intro e he
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
      exact stamp_before o b (h.before w hw x List.mem_cons_self)
    simp only [quartet,List.cons_append,List.nil_append,List.map_cons,List.pairwise_cons,
      List.forall_mem_cons]
    have ht (s p b : Bool) : Wick.InOrder (stamp π τ (true,x,s)) (stamp π τ (p,x,b)) :=
      Or.inl (Or.inr ⟨rfl,Or.inl rfl⟩)
    have hf : Wick.InOrder (stamp π τ (false,x,true)) (stamp π τ (false,x,false)) :=
      Or.inl (Or.inr ⟨rfl,Or.inr rfl⟩)
    exact ⟨⟨ht _ _ _,ht _ _ _,ht _ _ _,hb _ _⟩,⟨ht _ _ _,ht _ _ _,hb _ _⟩,
      ⟨hf,hb _ _⟩,hb _ _,h.order⟩
  before := by
    intro e he
    simp only [quartet,List.cons_append,List.nil_append,List.mem_cons] at he
    rcases he with rfl|rfl|rfl|rfl|he <;> first | exact (List.pairwise_cons.mp hz).1 |
      exact h.tail.before e he

def sitePoly (o : V → ℕ) (J : V → V → ℝ) (π : X → V) (τ : X → ℝ)
    (u : ℝ) (x : X) : Op V :=
  1 + (u/2) • (evalWord o J π τ (countPair x true) + evalWord o J π τ (countPair x false)) +
    coeff u • evalWord o J π τ (quartet x)

def rowFactor (o : V → ℕ) (J : V → V → ℝ) (π : X → V) (τ : X → ℝ)
    (G : X → Dir → ℝ) (φ : X → ℝ) (u : ℝ) (x : X) : Op V :=
  sitePoly o J π τ u x + (φ x • (sitePoly o J π τ u x * atSite (π x) (pauli (spinTag none))) +
    ∑ a, G x a • ∑ b, sg (axis a) b • vertexMat o J π τ x a b)

end Gas.Hub

end Kondo
