module

public import Kondo.WalkTrace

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

theorem pair_matrix (h : Graph J η T) (n : ℕ) :
    (T^n+T^(n+1)) * (T^n+T^(n+1))ᵀ * (1-T) =
      (T^(2*n)+T^(2*n+1))-(T^(2*(n+1))+T^(2*(n+1)+1)) := by
  rw [transpose_add,transpose_pow,transpose_pow,h.sym,mul_sub,mul_one]
  simp only [add_mul,mul_add]
  simp only [← pow_add,← pow_succ]
  rw [show n+n=2*n by omega,show n+(n+1)=2*n+1 by omega,show n+1+n=2*n+1 by omega,
    show n+1+(n+1)=2*(n+1) by omega,show 2*n+1+1=2*(n+1) by omega]
  abel

theorem smooth_step (h : Graph J η T) (X P : Matrix V V ℝ) (n : ℕ) :
    (∑ i, mixed X ((1-T) *ᵥ pair T n i) (P *ᵥ pair T n i))/Fintype.card V =
      2*(smooth T (X*P) n - smooth T (X*P) (n+1)) := by
  have hc (i : V) : pair T n i = (T^n+T^(n+1)).col i := rfl
  simp only [hc,contract h]
  rw [pair_matrix h]
  simp only [sub_mul,add_mul,trace_sub,trace_add,smooth,monitor]
  ring

omit [DecidableEq V] in
theorem average {f : V → ℝ} [Nonempty V] (h : ∀ i, |f i| ≤ c) :
    |(∑ i, f i)/Fintype.card V| ≤ c := by
  rw [abs_div,Nat.abs_cast,div_le_iff₀ (by positivity)]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h i)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]))

end Diffusion

end Kondo
