module

public import Kondo.WalkShift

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

theorem one_hop (i : Honey L) (u : Honey L → ℝ) :
    (∑ j, walk L i j * u j) = (∑ a, u (honeyStep i a))/3 := by
  simp only [walk,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,honeyJ,bonds,
    Finset.mul_sum,Finset.sum_mul,ite_mul,mul_ite,zero_mul,mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,↓reduceIte,← Finset.mul_sum]
  ring

theorem two_hop (i : Honey L) (u : Honey L → ℝ) :
    (∑ j, (walk L^2) i j * u j) =
      (∑ a, ∑ b, u (honeyStep (honeyStep i a) b))/9 := by
  simp only [sq,Matrix.mul_apply,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← Finset.mul_sum,one_hop,← Finset.sum_div]
  ring

theorem Invariant.commute {M : Matrix (Honey L) (Honey L) ℝ} (h : Invariant M) :
    Commute (walk L^2) M := by
  change walk L^2 * M = M * walk L^2
  have hs : (walk L^2)ᵀ = walk L^2 := by rw [transpose_pow,(honey_graph L).sym]
  ext i j
  have he (k : Honey L) : M i k * (walk L^2) k j = (walk L^2) j k * M i k := by
    rw [mul_comm]
    exact congrArg (fun A : Matrix (Honey L) (Honey L) ℝ => A j k * M i k) hs
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [he]
  rw [two_hop i (fun k => M k j),two_hop j (M i)]
  simp only [twice,h.exchange i j]
  cases i.1 <;> cases j.1 <;>
    simp only [Bool.false_eq_true,↓reduceIte,neg_sub] <;> rw [sum_comm]

end Diffusion

end Kondo
