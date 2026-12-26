module

public import Kondo.BlochRow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bloch

open Real DOS Diffusion
open scoped ComplexConjugate

variable {N L : ℕ} [NeZero N] {x y a b z u v : ℂ} {s d g r t : ℝ}

variable {K : Honey L → Honey L → ℝ} {v : Bool → ℂ} {k : Point L}

theorem energy_eq (hk : Regular K r) (ht : Diffusion.Invariant (Matrix.of K))
    (he : ∀ i, (∑ j, (K i j:ℂ)*plane k v j) = ((r-t:ℝ):ℂ)*plane k v i) :
    energy K v k = 2*t*mass v := by
  have ha (p : Bool) :
      (∑ j, K (p,0) j * ‖v p-plane k v j‖^2) =
        (r-2*(r-t))*‖v p‖^2 + ∑ j, K (p,0) j * ‖plane k v j‖^2 :=
    align _ _ _ (hk.row _) (by rw [he]; simp [plane])
  have hh : (∑ p, ∑ j, K (p,0) j * ‖plane k v j‖^2) =
      ∑ q, r * ‖v q‖^2 := by
    simp_rw [Fintype.sum_prod_type (f := fun j : Honey L => _)]
    rw [sum_comm]
    exact sum_congr rfl fun q _ => column_mass hk ht v k q
  simp only [energy,ha,sum_add_distrib,hh,Fintype.sum_bool,mass]
  ring

theorem projection {w : Honey L → ℝ} (hk : Regular K r)
    (ht : Diffusion.Invariant (Matrix.of K))
    (he : Matrix.of K *ᵥ w = (r-t) • w) (k : Point L) :
    energy K (lift w k) k = 2*t*mass (lift w k) :=
  energy_eq hk ht (lift_eigen ht he k)

end Bloch

end Kondo
