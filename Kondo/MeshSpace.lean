module

public import Kondo.MeshShift
public import Kondo.PiWalk

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open Conduct
variable {m : ℕ} {x : Cube m} {d : Six}

def spatial (m : ℕ) := oneBody (cubeJ m)

theorem spatial_sym (m : ℕ) : (spatial m)ᵀ = spatial m := by
  ext i j
  exact congrArg Neg.neg (cube_symm j i)

theorem spatial_sq (u : Cube m → ℝ) (x : Cube m) :
    ((spatial m * spatial m) *ᵥ u) x = 6 * u x + ∑ d, u (straight x d) := by
  have hh := square_action x (fun i => (u i:ℂ))
  rw [← mulVec_mulVec]
  apply Complex.ofReal_injective
  simpa only [Matrix.mulVec,dotProduct,hopping,spatial,oneBody,of_apply,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_neg,neg_mul,Finset.sum_neg_distrib,
    mul_neg,neg_neg] using hh

def foldDiff (m : ℕ) (d : Six) :=
  (1 : Matrix (Cube m) (Cube m) ℝ) + Matrix.of (fun x y => if straight x d = y then (1:ℝ) else 0)

theorem fold_vec (u : Cube m → ℝ) (x : Cube m) (d : Six) :
    (foldDiff m d *ᵥ u) x = u x + u (straight x d) := by
  rw [foldDiff,Matrix.add_mulVec,one_mulVec,Pi.add_apply]
  simp [Matrix.mulVec,dotProduct,ite_mul]

theorem spatial_form (u : Cube m → ℝ) (x : Cube m) :
    ((spatial m * spatial m) *ᵥ u) x = ∑ d, (u x + u (straight x d)) := by
  rw [spatial_sq,Finset.sum_add_distrib,sum_const,nsmul_eq_mul,card_univ]
  norm_num [Six,Axis,Fintype.card_prod]

theorem fold_comm (m : ℕ) (d : Six) :
    foldDiff m d * (spatial m * spatial m) = spatial m * spatial m * foldDiff m d := by
  apply Matrix.mulVec_injective
  funext u x
  rw [← mulVec_mulVec u (foldDiff m d),← mulVec_mulVec u (spatial m * spatial m),fold_vec,spatial_form,spatial_form,spatial_form,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have hh : straight (straight x d) e = straight (straight x e) d := by
    unfold straight step
    abel
  rw [fold_vec,fold_vec,hh]
  abel

end Mesh

end Kondo
