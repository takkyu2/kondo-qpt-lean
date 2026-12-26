module

public import Kondo.NoiseContract
public import Kondo.NoiseDifferentiate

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

def flux (p : J → I) (a A : J → ℝ) (K : J → J → ℝ) (C : I → I → ℝ)
    (G : List I → ℝ) (W : List J) :=
  pick W (fun i w => a i*mix p A K w (remainder C G (p i)))

def delta (p : J → I) (a A : J → ℝ) (C : I → I → ℝ) (i j : J) :=
  -(a i*A j+A i*a j)*C (p i) (p j)

theorem flux_cons (p : J → I) (a A : J → ℝ) (K : J → J → ℝ)
    (hc : ∀ x y, C y x = -C x y) (hs : Skew G) (i : J) (W : List J) :
    flux p a A K C G (i::W) =
      (a i*mix p A K W (fun w => G (p i::w)) +
        A i*flux p a A K C (fun w => G (p i::w)) W) +
      pick W (fun j w => delta p a A C i j * mix p A K w G +
        K i j * flux p a A K C G w) := by
  let R := fun j w => a j*mix p A K w (remainder C G (p j))
  have hu (j : J) (w : List J) :
      a j*mix p A K (i::w) (remainder C G (p j)) =
      a i * (-((A j*C (p i) (p j))*mix p A K w G)) -
      A i * (a j*mix p A K w (remainder C (fun u => G (p i::u)) (p j))) -
      delta p a A C i j*mix p A K w G + cut K i w (R j) := by
    rw [mix_cons,remainder_cons hc hs,mix_sub,mix_mul]
    rw [show cut K i w (R j) =
      a j * cut K i w (fun u => mix p A K u (remainder C G (p j))) from
        cut_factor K i w _ (a j)]
    unfold delta
    ring
  unfold flux
  rw [pick_cons,mix_remainder]
  simp_rw [hu]
  rw [pick_add,pick_sub,pick_sub,pick_mul,pick_mul,pick_cut_swap,pick_add,pick_cut,pick_cut K i W (fun w => pick w R)]
  have hn (F : J → List J → ℝ) : pick W (fun j w => -F j w) = -pick W F := by
    simpa only [neg_one_mul] using pick_mul W (-1) F
  rw [hn]
  change _ = _ + (_ + cut K i W (fun w => pick w R))
  ring

end Noise

end Kondo
