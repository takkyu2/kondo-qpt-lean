module

public import Kondo.ReefRows
public import Kondo.ReefInject
public import Kondo.ReefMin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reef

open Real DOS Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


open Reverse Axis Diffusion
variable {L : ℕ} {d : ℝ}

def upperRow (d : ℝ) (k : Point L) (a : ℂ) :=
  ∑ j : Point L, linkA L d j.1 j.2 * loss k a a j

def lowerRow (d : ℝ) (k : Point L) (a b : ℂ) :=
  ∑ j : Point L, linkB L d j.1 j.2 * loss k a b j

theorem split_rows (hd : Size L d) (k : Point L) (v : Bool → ℂ) :
    energy (freeK (honeyJ L) d) v k =
      upperRow d k (v true) + upperRow d k (v false) + 2*lowerRow d k (v true) (v false) := by
  unfold Bloch.energy
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,same_origin hd,plane]
  have he := cross_origin hd k (v true) (v false)
  unfold upperRow lowerRow loss at *
  simp only [Fintype.sum_prod_type,linkB] at he ⊢
  linarith only [he]

theorem upper_min (hd : Size L d) (k : Point L) (a : ℂ) :
    unitFee L d * sample sameSide (loss k a a) ≤ upperRow d k a := by
  have hn := hd.box
  exact sample_le (by omega) same_data.1 same_data.2
    (fun i => (Radial.parameters hd).1.nn (true,0) (true,i)) (fun _ => sq_nonneg _)
    (fun _ hs => same_min hd hs)

theorem lower_min (hd : Size L d) (k : Point L) (a b : ℂ) :
    unitFee L d * sample across (loss k a b) ≤ lowerRow d k a b := by
  have hn := hd.box
  exact sample_le (by omega) across_data.1 across_data.2
    (fun i => (Radial.parameters hd).1.nn (true,0) (false,i)) (fun _ => sq_nonneg _)
    (fun _ hs => across_min hd hs)

end Reef

end Kondo
