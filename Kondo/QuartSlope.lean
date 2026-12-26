module

public import Kondo.QuartDress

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

theorem slope_at (C : Mix X → Mix X → ℝ) (K : X → X → ℝ) (u : ℝ)
    (z : Mix X) (o : Bool) (x : X) (t : Bool)
    (h : ∀ y, C z (whole y) = kernel K (o,x,t) y) (y : X)
    (R : List (Mix X) → ℝ) (hr : Skew R) (w : List (Mix X)) :
    slope C z u y R w = orientKernel K o x y * u *
      (R (whole (o,y,t)::w) / 2 - R ((cubic o y t).map whole ++ w)) := by
  have he := hr.skip (whole (true,y,!t)) (whole (false,y,!t)) (whole (o,y,t)) w
  cases o <;> cases t <;> simp only [Bool.not_true,Bool.not_false] at he <;>
    simp [slope,gradient_at,density,hit_at,h,orientKernel,kernel,pairing,diagonalSpin,
      prependPair_at,cubic] <;> rw [he] <;> ring

variable [Fintype X]

def RootLaw (J : X → Dir → ℝ) (F L : X → X → ℝ) (u : ℝ) (A : Series X) :=
  ∀ z f, root (mixed F L) z (A f) =
    (∑ x, (input J 0).link (mixed F L) z x A f) +
    ∑ x, slope (mixed F L) z u x (A f)

structure System (J : X → Dir → ℝ) (F L : X → X → ℝ) (u : ℝ) (A : Series X) : Prop where
  skew : SkewState A
  root : RootLaw J F L u A

theorem System.eq (h : System J F L u A) : Equation J F L u A where
  skew := h.skew
  first K z o x t hk f w := by
    have he := congrFun (h.root z f) w
    simp only [root_at,Pi.add_apply,Finset.sum_apply,link_spin _ _ _ _ _ _ hk,
      slope_at _ _ _ _ _ _ _ hk _ _ (h.skew f)] at he
    unfold extra relay
    rw [sub_eq_iff_eq_add.mp he]
    abel

theorem system (hs : Surface s) (J : X → Dir → ℝ) (φ : X → ℝ) (F L : X → X → ℝ)
    (u : ℝ) : System J F L u (series s J φ F L u) where
  skew := series_skew _ _ _ _ _ _
  root z f := by
    have h := balance (J := J) (φ := φ) (F := F) (L := L) hs
    have he := DFunLike.congr_fun (h.eq z) f
    simp only [LinearMap.comp_apply,LinearMap.sum_apply] at he
    unfold series
    rw [LinearMap.comp_apply,dress_root _ _ _ _ (h.skew f) hs.1,he,map_sum,
      show s.toFinset = univ by ext; simp [hs.2]]
    refine congrArg (· + _) (sum_congr rfl fun x _ => ?_)
    simp only [Data.link_at,map_sum,map_smul,LinearMap.comp_apply,dress_hit _ _ _ _ _ (h.skew _)]

end Gas.Hub

end Kondo
