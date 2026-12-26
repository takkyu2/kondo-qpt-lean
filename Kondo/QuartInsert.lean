module

public import Kondo.HubLaw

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

def coeff (u : ℝ) := (u/2)^2 - u

def poly (u : ℝ) (a b : Fork I) : WordOp I :=
  LinearMap.id + (u/2) • (prependPair a + prependPair b) +
    coeff u • (prependPair a).comp (prependPair b)

def gradient (C : I → I → ℝ) (z : I) (u : ℝ) (a b : Fork I) : WordOp I :=
  (u/2) • (hit C z a + hit C z b) -
    u • ((hit C z a).comp (prependPair b) + (hit C z b).comp (prependPair a))

def density (x : X) (s : Bool) : Fork (Mix X) :=
  some (whole (true,x,s),whole (false,x,s))

def vertex (u : ℝ) (x : X) := poly u (density x true) (density x false)

variable (C : I → I → ℝ) (z : I) (u : ℝ) (a b c : Fork I)

theorem poly_at (G : List I → ℝ) :
    poly u a b G = G + (u/2) • (prependPair a G + prependPair b G) +
      coeff u • prependPair a (prependPair b G) := rfl

theorem gradient_at (G : List I → ℝ) :
    gradient C z u a b G = (u/2) • (hit C z a G + hit C z b G) -
      u • (hit C z a (prependPair b G) + hit C z b (prependPair a G)) := rfl

theorem poly_skew (h : Skew G) : Skew (poly u a b G) := by
  intro U V R
  simp only [poly_at,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h U V R,
    prependPair_skew h _ U V R,prependPair_skew (prependPair_skew h _) _ U V R]
  ring

theorem poly_pair (h : Skew G) :
    poly u a b (prependPair c G) = prependPair c (poly u a b G) := by
  rw [poly_at,poly_at,map_add,map_add,map_smul,map_smul,map_add,
    pair_prependPair h a c,pair_prependPair h b c,
    pair_prependPair (prependPair_skew h b) a c]

theorem poly_lead (h : Skew G) :
    poly u a b (lead z G) = lead z (poly u a b G) := by
  rw [poly_at,poly_at,map_add,map_add,map_smul,map_smul,map_add,
    lead_prependPair h z a,lead_prependPair (prependPair_skew h b) z a,
    lead_prependPair h z b]

theorem poly_hit (h : Skew G) :
    poly u a b (hit C z c G) = hit C z c (poly u a b G) := by
  rw [poly_at,poly_at,map_add,map_add,map_smul,map_smul,map_add,
    hit_prependPair h C z c a,hit_prependPair (prependPair_skew h b) C z c a,
    hit_prependPair h C z c b]

theorem poly_gradient (d : Fork I) (h : Skew G) :
    poly u a b (gradient C z u c d G) = gradient C z u c d (poly u a b G) := by
  rw [gradient_at,gradient_at,map_sub,map_smul,map_smul,map_add,map_add,
    poly_hit C z u a b c h,poly_hit C z u a b d h,
    poly_hit C z u a b c (prependPair_skew h d),
    poly_hit C z u a b d (prependPair_skew h c),poly_pair u a b d h,poly_pair u a b c h]

end Gas.Hub

end Kondo
