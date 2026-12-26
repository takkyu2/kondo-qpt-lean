module

public import Kondo.WickMap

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

/-- A spin-only vertex or a creation-annihilation pair. -/
abbrev Fork (I : Type) := Option (I × I)

def prependPair (u : Fork I) : (List I → ℝ) →ₗ[ℝ] (List I → ℝ) :=
  match u with
  | none => LinearMap.id
  | some (x,y) => LinearMap.pi fun w => LinearMap.proj (x::y::w)

def lead (x : I) : (List I → ℝ) →ₗ[ℝ] (List I → ℝ) :=
  LinearMap.pi fun w => LinearMap.proj (x::w)

def hit (C : I → I → ℝ) (z : I) (u : Fork I) : (List I → ℝ) →ₗ[ℝ] (List I → ℝ) :=
  match u with
  | none => 0
  | some (x,y) => C z x • lead y - C z y • lead x

def root (C : I → I → ℝ) (z : I) : (List I → ℝ) →ₗ[ℝ] (List I → ℝ) where
  toFun G w := G (z::w) - cut C z w G
  map_add' G F := by
    ext w
    have h : cut C z w (G+F) = cut C z w G + cut C z w F := by
      induction w generalizing G F with
      | nil => simp
      | cons x w ih =>
        rw [cut_cons,cut_cons,cut_cons,Pi.add_apply,smul_add,
          show (fun v => (G+F) (x::v)) = (fun v => G (x::v)) + (fun v => F (x::v)) from rfl,ih]
        abel
    rw [h,Pi.add_apply,Pi.add_apply]; abel
  map_smul' a G := by
    ext w
    simp only [Pi.smul_apply,RingHom.id_apply,smul_sub]
    rw [show (a • G) = fun v => a • G v from rfl,cut_factor]

variable {G : List I → ℝ}

theorem lead_at (x : I) (G : List I → ℝ) (w : List I) : lead x G w = G (x::w) := rfl

theorem prependPair_at (x y : I) (G : List I → ℝ) (w : List I) :
    prependPair (some (x,y)) G w = G (x::y::w) := rfl

theorem prependPair_none (G : List I → ℝ) : prependPair none G = G := rfl

theorem root_at (C : I → I → ℝ) (z : I) (G : List I → ℝ) (w : List I) :
    root C z G w = G (z::w) - cut C z w G := rfl

theorem hit_at (C : I → I → ℝ) (z x y : I) (G : List I → ℝ) (w : List I) :
    hit C z (some (x,y)) G w = C z x * G (y::w) - C z y * G (x::w) := rfl

theorem prependPair_skew (h : Skew G) (u : Fork I) : Skew (prependPair u G) := by
  rcases u with _|⟨x,y⟩
  · exact h
  exact h.tail [x,y]

theorem root_prependPair (h : Skew G) (C : I → I → ℝ) (z : I) (u : Fork I) :
    root C z (prependPair u G) = prependPair u (root C z G) + hit C z u G := by
  rcases u with _|⟨x,y⟩
  · simp [hit,prependPair_none]
  ext w
  rw [root_at,prependPair_at,Pi.add_apply,prependPair_at,root_at,hit_at,← h.skip x y z,cut_cons,cut_cons]
  simp only [smul_eq_mul]
  change G (z::x::y::w) - cut C z w (fun v => G (x::y::v)) = _
  ring

theorem lead_prependPair (h : Skew G) (z : I) (u : Fork I) :
    lead z (prependPair u G) = prependPair u (lead z G) := by
  rcases u with _|⟨x,y⟩
  · rfl
  ext w
  exact (h.skip x y z w).symm

theorem hit_prependPair (h : Skew G) (C : I → I → ℝ) (z : I) (u v : Fork I) :
    hit C z u (prependPair v G) = prependPair v (hit C z u G) := by
  rcases u with _|⟨x,y⟩
  · simp [hit]
  simp only [hit,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,
    lead_prependPair h]

end Gas

end Kondo
