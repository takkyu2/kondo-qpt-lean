module

public import Kondo.WalkEstimate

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

omit [DecidableEq V] in
theorem spin_nn (hw : State ω) (v η : V → ℝ) : 0 ≤ v ⬝ᵥ (spin η ω *ᵥ v) := by
  have hh := hw.spin_form.2.2.2 V id (fun i => v i*η i)
  simp only [spin,Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum]
  refine hh.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  simp only [id]
  ring

omit [DecidableEq V] in
theorem diagonal_max (hw : State ω) (T : Matrix V V ℝ) (η : V → ℝ) (i j : V) :
    let A := Tᵀ * spin η ω * T
    A i j + A j i ≤ A i i + A j j := by
  have he (i j : V) : (Tᵀ * spin η ω * T) i j = T.col i ⬝ᵥ (spin η ω *ᵥ T.col j) := by
    rw [Matrix.mul_assoc]
    rfl
  dsimp only
  simp only [he]
  have ht := spin_nn hw (T.col i-T.col j) η
  rw [Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub] at ht
  linarith only [ht]

theorem trace_max (hp : P ∈ doublyStochastic ℝ V)
    (hh : ∀ i j, X i j + X j i ≤ X i i + X j j) (hs : Pᵀ = P) :
    trace (P*X) ≤ trace X := by
  have ht := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (hh i j) (hp.1 i j)
  have hc : (∑ i, ∑ j, P i j * X i j) = trace (P*X) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      change P j i * X j i = P i j * X j i
      rw [show P j i = P i j from congrArg (fun A : Matrix V V ℝ => A i j) hs]
  have hd : (∑ i, ∑ j, P i j*X j j) = trace X := by
    rw [sum_comm]
    simp only [trace,diag_apply,← Finset.sum_mul,sum_col_of_mem_doublyStochastic hp,one_mul]
  simp only [mul_add,sum_add_distrib] at ht
  rw [hc,hd] at ht
  have he : (∑ i, ∑ j, P i j*X i i) = trace X := by
    simp only [trace,diag_apply,← Finset.sum_mul,sum_row_of_mem_doublyStochastic hp,one_mul]
  rw [he] at ht
  change trace (P*X)+trace (P*X) ≤ trace X+trace X at ht
  linarith

end Diffusion

end Kondo
