module

public import Kondo.JointBands
public import Kondo.JointLevels

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Joint

open Real

variable {V : Type} [Fintype V] [DecidableEq V] {A B X Z : Matrix V V ℝ}
  {a b x v : V → ℝ} {c t r : ℝ} {i j : V}

open Diffusion Readout
variable {K U : V → V → ℝ} {T : Matrix V V ℝ} {e τ η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {n : ℕ} {q d g : ℝ}

theorem basis (h : Regular K c) (ht : Tᵀ = T) (hh : Commute (T^2) (Matrix.of K)) :
    ∃ U e τ, Bands K T U e τ := by
  have ha : (Matrix.of K)ᵀ = Matrix.of K := by ext i j; exact h.sym j i
  obtain ⟨M,f,hf⟩ := common ha (show (T^2)ᵀ = T^2 by rw [transpose_pow,ht]) hh
  refine ⟨fun i j => M.U j i,fun i => c-M.e i,f,⟨?_,?_,?_⟩,?_⟩
  · intro k l
    have he := congrArg (fun X : Matrix V V ℝ => X k l) M.left
    rw [Matrix.one_apply] at he
    by_cases hkl : k=l <;> simpa only [Matrix.mul_apply,transpose_apply,ite_eq_left,ite_eq_right,hkl] using he
  · intro i j
    have he := congrArg (fun X : Matrix V V ℝ => X i j) M.right
    rw [Matrix.one_apply] at he
    by_cases hij : i=j <;> simpa only [Matrix.mul_apply,transpose_apply,ite_eq_left,ite_eq_right,hij] using he
  · intro j i
    have hx := congrArg (fun X : Matrix V V ℝ => X i j) M.eigen
    rw [Matrix.mul_apply,Matrix.mul_diagonal] at hx
    simp only [Matrix.of_apply] at hx
    simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,h.row]
    linarith only [hx]
  intro i
  funext j
  have hx := congrArg (fun X : Matrix V V ℝ => X j i) hf
  rw [Matrix.mul_diagonal,mul_comm] at hx
  exact hx

theorem honey_basis {L : ℕ} (hg : 0 < g) (h : Regular (freeK (honeyJ L) g) c) :
    ∃ U e τ, Bands (freeK (honeyJ L) g) (Trinomial.walk L) U e τ := by
  apply basis h (honey_graph L).sym
  simpa only [Diffusion.normal,inv_one,one_smul] using
    (translate_free (L := L) (c := 1) hg).commute

end Joint

end Kondo
