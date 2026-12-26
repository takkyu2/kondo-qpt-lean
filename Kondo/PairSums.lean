module

public import Kondo.PairStamp

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pairing

open Plane

variable {L : ℕ} {g u a k ε : ℝ} {d : Axis}
  {I D V : Type} [Fintype I] [Fintype D] [Fintype V] {p : I → V} {q : D → V}

variable {p : Bool × I → V} {q : D → V} {ω : Op V →ₗ[ℝ] ℝ}

def mixed (X : V → Op V) (ω : Op V →ₗ[ℝ] ℝ) (i j : V) :=
  ω (X i * atSite j locZ)

def combine (p : Bool × I → V) (q : D → V) (α : I → ℝ) (β : D → ℝ)
    (Z : V → V → ℝ) :=
  ∑ i, ∑ j, α i * β j * (Z (p (false,i)) (q j) + Z (p (true,i)) (q j))

theorem combine_eq (X : V → Op V) (ω : Op V →ₗ[ℝ] ℝ)
    (p : Bool × I → V) (q : D → V) (α : I → ℝ) (β : D → ℝ) :
    ω ((∑ x, bundle p α x • X x) * M (stamp q β)) =
      combine p q α β (mixed X ω) := by
  rw [bundle,stamp_op,M,stamp_op,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [combine,mixed,add_mul,Finset.sum_mul,Finset.mul_sum,map_add,map_sum,
    smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,mul_add,mul_assoc,sum_add_distrib]
  rw [add_comm]
  congr 1 <;> rw [sum_comm] <;>
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem combine_sub (p : Bool × I → V) (q : D → V) (α : I → ℝ) (β : D → ℝ)
    (X Y : V → Op V) (ω : Op V →ₗ[ℝ] ℝ) (r : ℝ) :
    combine p q α β (mixed (fun i => r • (X i - Y i)) ω) =
      r * (combine p q α β (mixed X ω) - combine p q α β (mixed Y ω)) := by
  simp only [combine,mixed,smul_mul_assoc,sub_mul,map_smul,smul_eq_mul,map_sub,
    ← sum_sub_distrib,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Pairing

end Kondo
