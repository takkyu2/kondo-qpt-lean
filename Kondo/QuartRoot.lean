module

public import Kondo.QuartInsert

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {I X : Type} {G : List I → ℝ} {u : ℝ} {J : X → Dir → ℝ}
  {F L : X → X → ℝ} {φ : X → ℝ} {s : List X} {A : Series X}

variable (C : I → I → ℝ) (z : I) (u : ℝ) (a b : Fork I)

theorem hit_self (h : Skew G) : hit C z a (prependPair a G) = 0 := by
  rcases a with _|⟨x,y⟩
  · simp [hit]
  ext W
  rw [hit_at,prependPair_at,prependPair_at]
  have h₁ : G (x::y::y::W) = 0 := by
    by_contra hn
    simpa using h.nodup hn
  have h₂ : G (x::y::x::W) = 0 := by
    by_contra hn
    simpa using h.nodup hn
  simp [h₁,h₂]

theorem pair_square (h : Skew G) (ha : a ≠ none) :
    prependPair a (prependPair a G) = 0 := by
  obtain ⟨⟨x,y⟩,rfl⟩ := Option.ne_none_iff_exists'.mp ha
  ext W
  rw [prependPair_at,prependPair_at,Pi.zero_apply]
  by_contra hn
  simpa using h.nodup hn

theorem poly_swap (h : Skew G) : poly u a b G = poly u b a G := by
  rw [poly_at,poly_at,pair_prependPair h,add_comm (prependPair a G)]

theorem hit_poly (h : Skew G) :
    hit C z a (poly u a b G) =
      hit C z a G + (u/2) • hit C z a (prependPair b G) := by
  rw [poly_at,map_add,map_add,map_smul,map_smul,map_add,hit_self C z a h,
    hit_self C z a (prependPair_skew h b),smul_zero,add_zero,zero_add]

theorem hit_twice (h : Skew G) (hb : b ≠ none) :
    hit C z a (prependPair b (poly u a b G)) = hit C z a (prependPair b G) := by
  rw [← poly_pair u a b b h,hit_poly C z _ _ _ (prependPair_skew h b),
    pair_square b h hb,map_zero,smul_zero,add_zero]

theorem root_poly (h : Skew G) (ha : a ≠ none) (hb : b ≠ none) :
    root C z (poly u a b G) = poly u a b (root C z G) +
      gradient C z u a b (poly u a b G) := by
  rw [gradient_at,hit_twice C z u a b h hb,hit_poly C z u a b h,poly_swap u a b h,
    hit_twice C z u b a h ha,hit_poly C z u b a h,poly_swap u b a h]
  rw [poly_at,poly_at,map_add,map_add,map_smul,map_smul,map_add,
    root_prependPair h C z a,root_prependPair (prependPair_skew h b) C z a,
    root_prependPair h C z b,map_add,← hit_prependPair h C z b a]
  unfold coeff
  module

end Gas.Hub

end Kondo
