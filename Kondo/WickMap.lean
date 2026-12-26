module

public import Kondo.WickAlternating
public import Kondo.WickFinite

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I J : Type} {C : I → I → ℝ} {F : List I → ℝ} {U : List I}

theorem cut_cov (D : I → I → ℝ) (x : I) (A : List I) (f : List I → ℝ)
    (hc : ∀ y ∈ A, C x y = D x y) : cut C x A f = cut D x A f := by
  induction A generalizing f with
  | nil => rfl
  | cons y A ih =>
    rw [cut_cons,cut_cons,hc y (by simp),ih _ (fun z hz => hc z (by simp [hz]))]

theorem cut_map (D : J → J → ℝ) (x : I) (u : I → J) (A : List I) (f : List J → ℝ)
    (hc : ∀ y, D (u x) (u y) = C x y) :
    cut D (u x) (A.map u) f = cut C x A (fun w => f (w.map u)) := by
  induction A generalizing f with
  | nil => rfl
  | cons y A ih =>
    rw [List.map_cons,cut_cons,cut_cons,hc,ih]
    rfl

theorem pf_map (D : J → J → ℝ) (u : I → J) (A : List I)
    (hc : ∀ x y, D (u x) (u y) = C x y) : pf D (A.map u) = pf C A := by
  induction A using (measure (fun w : List I => w.length)).wf.induction with
  | _ A ih =>
    cases A with
    | nil => simp
    | cons z A =>
      rw [List.map_cons,pf_cons,pf_cons,cut_map D z u A _ (hc z)]
      exact cut_congr fun w hw => ih w (show w.length < (z::A).length by simp; omega)

theorem Skew.map (u : J → I) (h : Skew F) : Skew (fun W => F (W.map u)) := by
  intro A B R
  simp only [List.map_append]
  simpa only [List.length_map] using h (A.map u) (B.map u) (R.map u)

theorem Skew.pair (h : Skew F) (x y : I) (W : List I) :
    F (x::y::W) = -F (y::x::W) := by
  simpa using h [x] [y] W

theorem Skew.skip (h : Skew F) (x y z : I) (W : List I) :
    F (z::x::y::W) = F (x::y::z::W) := by
  simpa using h [z] [x,y] W

end Wick

end Kondo
