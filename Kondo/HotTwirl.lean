module

public import Kondo.HotUnits
public import Kondo.HotShift

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Hot

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X Y B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m n : ℕ}
  {S R : Finset V} {i j : V}

def step (o : V → ℕ) (i : V) (d : Orb) (σ : Signs) :=
  ∑ a, signBit (σ a) • tile o i a (slide d a)

theorem step_local (o : V → ℕ) (i : V) (d : Orb) (σ : Signs) :
    ∃ C, Graded (bit d) C ∧ step o i d σ = place o i (bit d) C := by
  refine ⟨∑ a, signBit (σ a) • E a (slide d a),?_,?_⟩
  · rw [Graded,Finset.mul_sum,Finset.sum_mul,Finset.smul_sum]
    refine sum_congr rfl fun a _ => ?_
    have hh := E_grade a (slide d a)
    rw [slide_color] at hh
    rw [mul_smul_comm,smul_mul_assoc,hh,smul_comm]
  simp only [step,tile,slide_color,place_sum,place_smul]

theorem step_id (o : V → ℕ) (i : V) (d : Orb) (σ : Signs) :
    step o i d σ * (step o i d σ)ᵀ = 1 := by
  rw [step,Matrix.transpose_sum,Finset.sum_mul,← tile_id o i]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum,sum_eq_single a]
  · rw [transpose_smul,tile_tr,smul_mul_assoc,mul_smul_comm,smul_smul,sign_square,
      one_smul,tile_mul,ite_eq_left rfl]
  · intro b _ h
    have hn : slide d a ≠ slide d b := (shift d).injective.ne (Ne.symm h)
    rw [transpose_smul,tile_tr,smul_mul_assoc,mul_smul_comm,tile_mul,ite_eq_right hn,smul_zero,smul_zero]
  simp

end Hot

end Kondo
