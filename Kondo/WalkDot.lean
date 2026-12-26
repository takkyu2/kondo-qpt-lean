module

public import Kondo.WalkEnergy
public import Kondo.WalkPacket

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Diffusion

open Real Trinomial

variable {V : Type} [Fintype V] [DecidableEq V] {J K : V → V → ℝ} {η f v w : V → ℝ}
  {T B P X Y : Matrix V V ℝ} {o : V → ℕ} {ω : Op V →ₗ[ℝ] ℝ}
  {a g C D ε k e r s t c : ℝ} {n m L : ℕ} {i j : V}

theorem Graph.dot (h : Graph J η T) (i : V) (n m : ℕ) :
    packet T n i ⬝ᵥ packet T m i = (T^(n+m)) i i := by
  have he : (T^n)ᵀ = T^n := by rw [transpose_pow,h.sym]
  rw [pow_add,← he,Matrix.mul_apply]
  rfl

theorem Graph.norm (h : Graph J η T) (i : V) (n : ℕ) :
    packet T n i ⬝ᵥ packet T n i = (T^(2*n)) i i := by rw [h.dot,two_mul]

theorem Graph.neighbor (h : Graph J η T) (i : V) (n : ℕ) :
    packet T n i ⬝ᵥ packet T (n+1) i = 0 := by
  rw [h.dot,← add_assoc,← two_mul,h.odd]

theorem Graph.energy_single (h : Graph J η T) (i : V) (n : ℕ) :
    energy T (packet T n i) = (T^(2*n)) i i := by
  rw [energy,sub_mulVec,one_mulVec,step,dotProduct_sub,h.neighbor,sub_zero,h.norm]

theorem Graph.pair_norm (h : Graph J η T) (i : V) (n : ℕ) :
    pair T n i ⬝ᵥ pair T n i = (T^(2*n)) i i + (T^(2*(n+1))) i i := by
  rw [pair,add_dotProduct,dotProduct_add,dotProduct_add,h.neighbor,
    dotProduct_comm (packet T (n+1) i),h.neighbor,h.norm,h.norm,add_zero,zero_add]

theorem Graph.energy_pair (h : Graph J η T) (i : V) (n : ℕ) :
    energy T (pair T n i) = (T^(2*n)) i i - (T^(2*(n+1))) i i := by
  rw [energy,sub_mulVec,one_mulVec,pair,Matrix.mulVec_add,step,step,add_comm (packet T (n+1) i) (packet T (n+1+1) i),add_sub_add_right_eq_sub]
  rw [add_dotProduct,dotProduct_sub,dotProduct_sub,h.neighbor (n := n+1),
    dotProduct_comm (packet T (n+1) i),h.neighbor,h.norm,h.dot,show n+(n+1+1)=2*(n+1) by omega]
  ring

end Diffusion

end Kondo
