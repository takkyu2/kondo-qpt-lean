module

public import Kondo.InfoSource
public import Kondo.InfoCompare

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

theorem entropy (hu : Uᵀ * U = 1) (hu' : U * Uᵀ = 1) (hr : Rᵀ * R = 1)
    (hd : ∀ x, 0 < d x) (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (he : gram U p = diagonal d*gram R q*diagonal d) :
    (∑ i, p i * Real.log (p i)) ≤
      (∑ x, gram R (fun j => q j*Real.log (q j)) x x * d x^2) +
      ∑ x, gram R q x x * d x^2 * Real.log (d x^2) := by
  have hf : Frame (source R q (fun _ => 1)) (fun _ => 1) q := by
    simpa only [one_pow] using! source_frame hr hq (d := fun _ => 1) (fun _ => zero_lt_one)
  have hm (x : I) : ∑ j, (source R q (fun _ => 1) j x)^2 = gram R q x x := by
    rw [source_norm _ _ hq,one_pow,div_one]
  have hh := log_bound (source_frame hu hp hd) hf hp hq (fun x => pow_pos (hd x) 2)
    (source_common hd hp he) hm (source_pair U R hd hp hq) (weighted hu' R d q)
  have hi (i : I) :
      (∑ j, q j * (jointMat U R d i j)^2 * Real.log (p i)) = p i * Real.log (p i) := by
    rw [← Finset.sum_mul,joint_row hu he]
  simp only [hi] at hh
  rw [← weighted hu' R d]
  exact hh.trans (le_of_eq (congrArg₂ (· + ·)
    (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring) rfl))

end Info

end Kondo
