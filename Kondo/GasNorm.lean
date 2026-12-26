module

public import Kondo.LegCap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {V : Type} [Fintype V] {M P D Y : Op V} {a b t : ℝ}

theorem size_scalar (a : ℝ) (v : Config V → ℝ) : size (a • v) = |a| * size v := by
  apply (sq_eq_sq₀ (nonneg _) (mul_nonneg (abs_nonneg _) (nonneg _))).mp
  simp [size_sq,mul_pow,Finset.mul_sum]

theorem size_total {I : Type} (S : Finset I) (f : I → Config V → ℝ) :
    size (∑ i ∈ S, f i) ≤ ∑ i ∈ S, size (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [size]
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (size_add _ _).trans (add_le_add le_rfl ih)

def Relative (D P : Op V) (b : ℝ) :=
  ∀ v, size (D *ᵥ v) ≤ b * size (P *ᵥ v)

theorem Relative.sum {I : Type} (S : Finset I) {f : I → Op V} {c : I → ℝ}
    (h : ∀ i ∈ S, Relative (f i) P (c i)) :
    Relative (∑ i ∈ S, f i) P (∑ i ∈ S, c i) := by
  intro v
  rw [sum_mulVec,Finset.sum_mul]
  exact (size_total _ _).trans (sum_le_sum fun i hi => h i hi v)

theorem Relative.add (h : Relative D P a) (h' : Relative Y P b) :
    Relative (D+Y) P (a+b) := by
  intro v
  rw [add_mulVec,add_mul]
  exact (size_add _ _).trans (add_le_add (h _) (h' _))

theorem Relative.scale (h : Relative D P a) (t : ℝ) :
    Relative (t • D) P (|t| * a) := by
  intro v
  rw [smul_mulVec,size_scalar,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

end Polymer

end Kondo
