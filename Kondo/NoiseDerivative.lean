module

public import Kondo.NoiseFlux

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

theorem mix_deriv (p : J → I) {A : ℝ → J → ℝ} {B : ℝ → J → J → ℝ}
    (hc : ∀ x y, C y x = -C x y) (hs : Skew G) (W : List J)
    (ha : ∀ i, HasDerivAt (fun z => A z i) (a i) t)
    (hb : ∀ i j, HasDerivAt (fun z => B z i j) (delta p a (A t) C i j) t) :
    HasDerivAt (fun z => mix p (A z) (B z) W G) (flux p a (A t) (B t) C G W) t := by
  induction W using (measure (fun w : List J => w.length)).wf.induction generalizing G with
  | _ W ih =>
    cases W with
    | nil =>
      simp only [mix_nil,flux,pick_nil]
      exact hasDerivAt_const t _
    | cons i W =>
      rw [flux_cons _ _ _ _ hc hs]
      simp_rw [mix_cons,← pick_cut]
      have h₁ := (ha i).fun_mul (ih W (Nat.lt_succ_self _) (hs.tail [p i]))
      have h₂ (j : J) (w : List J) (hw : w.length+1 = W.length) :
          HasDerivAt (fun z => B z i j * mix p (A z) (B z) w G)
            (delta p a (A t) C i j * mix p (A t) (B t) w G +
             B t i j * flux p a (A t) (B t) C G w) t := by
        exact (hb i j).fun_mul (ih w (show w.length < (i::W).length by simp;omega) hs)
      exact h₁.fun_add (pick_deriv (F := fun z j w => B z i j * mix p (A z) (B z) w G) h₂)

end Noise

end Kondo
