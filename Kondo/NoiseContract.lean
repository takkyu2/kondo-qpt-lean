module

public import Kondo.NoiseMix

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

theorem mix_cut (p : J → I) (a : J → ℝ) (K : J → J → ℝ) (W : List J)
    (C : I → I → ℝ) (x : I) (G : List I → ℝ) :
    mix p a K W (fun w => cut C x w G) =
      pick W (fun i w => (a i*C x (p i))*mix p a K w G) := by
  induction W using (measure (fun w : List J => w.length)).wf.induction generalizing G with
  | _ W ih =>
    cases W with
    | nil => simp
    | cons i W =>
      rw [mix_cons,pick_cons]
      simp only [cut_cons,smul_eq_mul,mix_sub,mix_mul,mix_cons]
      rw [ih W (Nat.lt_succ_self _) (fun w => G (p i::w))]
      rw [cut_congr (g := fun w => pick w (fun y v => (a y*C x (p y))*mix p a K v G))
        (fun w hw => ih w (show w.length < (i::W).length by simp;omega) G)]
      have h (j : J) (w : List J) :
          (a j*C x (p j))*(a i*mix p a K w (fun u => G (p i::u)) +
              cut K i w (fun z => mix p a K z G)) =
            a i*((a j*C x (p j))*mix p a K w (fun u => G (p i::u))) +
              cut K i w (fun z => (a j*C x (p j))*mix p a K z G) := by
        rw [show cut K i w (fun z => (a j*C x (p j))*mix p a K z G) =
              (a j*C x (p j))*cut K i w (fun z => mix p a K z G) from
            cut_factor K i w (fun z => mix p a K z G) _]
        ring
      simp_rw [h]
      rw [pick_add,pick_mul,pick_cut_swap W K i (fun y v => (a y*C x (p y))*mix p a K v G)]
      ring

theorem mix_remainder (p : J → I) (a : J → ℝ) (K : J → J → ℝ) (W : List J)
    (C : I → I → ℝ) (x : I) (G : List I → ℝ) :
    mix p a K W (remainder C G x) =
      mix p a K W (fun u => G (x::u)) -
        pick W (fun i w => (a i*C x (p i))*mix p a K w G) := by
  unfold remainder
  rw [mix_sub,mix_cut]

theorem remainder_cons (hc : ∀ x y, C y x = -C x y) (hs : Skew G) (x y : I) :
    remainder C (fun u => G (x::u)) y =
      (fun w => C x y*G w - remainder C G y (x::w)) := by
  funext w
  rw [remainder,remainder,cut_cons,hc x y,smul_eq_mul,hs.pair x y]
  ring

end Noise

end Kondo
