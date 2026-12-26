module

public import Kondo.QuartRoot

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

def dress (u : ℝ) : List X → WordOp (Mix X) :=
  List.rec (motive := fun _ => WordOp (Mix X)) LinearMap.id
    (fun x _ D => (vertex u x).comp D)

def slope (C : Mix X → Mix X → ℝ) (z : Mix X) (u : ℝ) (x : X) :=
  gradient C z u (density x true) (density x false)

def series (s : List X) (J : X → Dir → ℝ) (φ : X → ℝ) (F L : X → X → ℝ)
    (u : ℝ) : Series X := (dress u s).comp (sumState s J φ F L)

variable (C : Mix X → Mix X → ℝ) (z : Mix X) (u : ℝ) (s : List X)
  {R : List (Mix X) → ℝ}

theorem dress_nil (R : List (Mix X) → ℝ) : dress u [] R = R := rfl

theorem dress_cons (x : X) (R : List (Mix X) → ℝ) :
    dress u (x::s) R = vertex u x (dress u s R) := rfl

theorem dress_skew (h : Skew R) : Skew (dress u s R) := by
  induction s with
  | nil => exact h
  | cons x s ih => exact poly_skew _ _ _ ih

theorem dress_pair (c : Fork (Mix X)) (h : Skew R) :
    dress u s (prependPair c R) = prependPair c (dress u s R) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [dress_cons,dress_cons,ih]
    exact poly_pair _ _ _ _ (dress_skew u s h)

theorem dress_lead (h : Skew R) :
    dress u s (lead z R) = lead z (dress u s R) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [dress_cons,dress_cons,ih]
    exact poly_lead _ _ _ _ (dress_skew u s h)

theorem dress_hit (c : Fork (Mix X)) (h : Skew R) :
    dress u s (hit C z c R) = hit C z c (dress u s R) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [dress_cons,dress_cons,ih]
    exact poly_hit _ _ _ _ _ _ (dress_skew u s h)

theorem dress_root (h : Skew R) (hn : s.Nodup) :
    root C z (dress u s R) = dress u s (root C z R) +
      ∑ x ∈ s.toFinset, slope C z u x (dress u s R) := by
  induction s with
  | nil => simp [dress_nil]
  | cons x s ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp hn
    have hk := dress_skew u s h
    simp only [dress_cons,vertex,List.toFinset_cons,sum_insert (by simpa using hx : x ∉ s.toFinset)]
    rw [root_poly C z _ _ _ hk (by simp [density]) (by simp [density]),ih hs,map_add,map_sum]
    simp_rw [slope,poly_gradient _ _ _ _ _ _ _ hk]
    abel

theorem series_skew (J : X → Dir → ℝ) (φ : X → ℝ) (F L : X → X → ℝ) :
    SkewState (series s J φ F L u) :=
  fun f => dress_skew u s ((input J φ).skew_build _ (mixed_skew F L) s f)

end Gas.Hub

end Kondo
