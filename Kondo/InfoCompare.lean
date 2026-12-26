module

public import Kondo.InfoNorm
public import Kondo.InfoLog

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Info

open Thermo

variable {V : Type} [Fintype V] {I : Type} [Fintype I] [DecidableEq I]
  {A B X Y : Op V} {U R C D : Matrix I I ℝ} {p q d α β m : I → ℝ} {w : I → I → ℝ}
  {a b u v t T : ℝ}

theorem log_bound (hu : Frame U α p) (hr : Frame R (fun _ => 1) q)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (ha : ∀ x, 0 < α x)
    (h1 : ∀ x, ∑ i, (U i x)^2 = m x) (h2 : ∀ x, ∑ j, (R j x)^2 = m x)
    (hw : ∀ i j, (joint α U R i j)^2 = w i j * p i)
    (he : (∑ i, ∑ j, w i j) = ∑ x, m x * α x) :
    (∑ i, ∑ j, w i j * Real.log (p i)) ≤
      (∑ i, ∑ j, w i j * Real.log (q j)) + ∑ x, m x * α x * Real.log (α x) := by
  refine log_compare hp hq ha he fun t ht => ?_
  let C := Matrix.of fun i j => joint α U R i j / line (p i) (q j) t
  exact le_trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    (maximizer (line_pos (hp i) (hq j) ht) (hw i j)).symm))
    (contract hu hr ha h1 h2 ht C)

end Info

end Kondo
