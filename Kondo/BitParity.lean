module

public import Kondo.PhysLeg

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold Clifford Mirror

variable {V : Type} [Fintype V]

theorem parity_t (o : V → ℕ) (i : V) (s : Bool) :
    allP V * (c o i s)ᵀ = -((c o i s)ᵀ * allP V) := by
  have h := congrArg Matrix.transpose (allP_anticomm o i s)
  rw [transpose_mul,transpose_neg,transpose_mul,allP_t] at h
  rw [h,neg_neg]

theorem parity_H (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) :
    allP V * H o J g u = H o J g u * allP V := by
  have hv (i : V) : allP V * atSite i (vertex g u) = atSite i (vertex g u) * allP V := by
    rw [allP,tensor_local,local_tensor,show diagonal parity * vertex g u =
      vertex g u * diagonal parity from vertex_even g u]
  have hm (i j : V) (s : Bool) :
      allP V * ((c o i s)ᵀ * c o j s) = ((c o i s)ᵀ * c o j s) * allP V := by
    rw [← mul_assoc,parity_t,neg_mul,mul_assoc,allP_anticomm,mul_neg,neg_neg,mul_assoc]
  change allP V * (kinetic o J + ∑ i, atSite i (vertex g u)) =
    (kinetic o J + ∑ i, atSite i (vertex g u)) * allP V
  simp only [kinetic,mul_add,add_mul,Finset.sum_mul,Finset.mul_sum,mul_neg,neg_mul,
    smul_mul_assoc,mul_smul_comm,hv,hm]

theorem leg_parity (o : V → ℕ) (i : Label V) :
    leg o i * allP V = -(allP V * leg o i) := by
  simp only [leg]
  split <;> simp only [parity_t,allP_anticomm,neg_neg]

def blockP (V : Type) [Fintype V] := twin (allP V)

theorem blockP_sq : blockP V * blockP V = 1 := by
  rw [blockP,twin,← mul_kronecker_mul,allPP,one_mul,one_kronecker_one]

theorem blockP_t : (blockP V)ᵀ = blockP V := by
  rw [blockP,twin,kron_t,allP_t,transpose_one]

theorem blockP_leg (i : Label V) :
    twin (leg (ordering V) i) * blockP V = -(blockP V * twin (leg (ordering V) i)) := by
  simp only [blockP,twin,← mul_kronecker_mul,leg_parity]
  ext ⟨_,_⟩ ⟨_,_⟩; simp

theorem blockP_right (A : Op V) : twinR A * blockP V = blockP V * twinR A := by
  simp only [blockP,twin,twinR,← mul_kronecker_mul,one_mul,mul_one]

theorem blockP_even (J : V → V → ℝ) (g u : ℝ) (A : Op V) :
    drift (-H (ordering V) J g u) A * blockP V = blockP V * drift (-H (ordering V) J g u) A := by
  simp only [drift,blockP,twin,add_mul,mul_add,← mul_kronecker_mul,one_mul,mul_one,
    neg_mul,mul_neg,parity_H]

theorem blockP_cross (q : Label V → ℝ) :
    crossing q (leg (ordering V)) * blockP V = -(blockP V * crossing q (leg (ordering V))) := by
  simp only [crossing,blockP,twin,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    ← mul_kronecker_mul,leg_parity,← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  ext ⟨_,_⟩ ⟨_,_⟩
  simp

end Pulse

end Kondo
