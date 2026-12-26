module

public import Kondo.WalkPerm
public import Kondo.WalkEnergy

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

def signal (A : Op V) (o : V → ℕ) (a : ℝ) (η : V → ℝ)
    (ω : Op V →ₗ[ℝ] ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => -(η i*η j) * ω (Slab.slab A o a i*atSite j locZ)

def spin (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => η i*η j * zz ω i j

def price (a C : ℝ) := √((1/(6*a)+32*a)*C)

theorem detect (A : Op V) (o : V → ℕ) (a : ℝ) (η v w : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) :
    mixed (signal A o a η ω) v w =
      -ω (Pulse.plane A o a (fun i => η i*v i)*M (fun j => η j*w j)) := by
  simp only [mixed,signal,Matrix.mulVec,dotProduct,Matrix.of_apply,Pulse.plane,M,
    Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,
    smul_eq_mul,← Finset.sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem Graph.square (h : Graph J η T) (v : V → ℝ) (σ : Equiv.Perm V) :
    (∑ i, (η i*v (σ i))^2) = v ⬝ᵥ v := by
  simp only [sq,mul_mul_mul_comm (η _) _ (η _),h.sign,one_mul]
  exact Equiv.sum_comp σ (fun i => v i*v i)

theorem Graph.energy_nn (h : Graph J η T) (v : V → ℝ) : 0 ≤ energy T v := by
  have he := h.amount v
  have hh : 0 ≤ Arrows.cost J (field J v) := sum_nonneg fun _ _ => Arrows.row_nn _ _ _
  linarith

end Diffusion

end Kondo
