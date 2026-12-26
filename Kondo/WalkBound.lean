module

public import Kondo.WalkSum
public import Kondo.WalkCompare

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

variable [Nonempty V]

theorem sandwich (h : Graph J η T) (hm : 1 < m) (hn : m ≤ n) (hp : P ∈ doublyStochastic ℝ V)
    (hc : 0 ≤ r) (hr : ∀ i ≤ n, Return T i) (ht : ∀ i ≤ n, Tested J T X i r ε)
    (hx : ∀ i j, -e - s ≤ X i j - Y i j ∧ X i j - Y i j ≤ e) :
    monitor T (Y*P) (2*m) - monitor T (Y*P) (2*n) ≤
      r*remainder m + (((n-m:ℕ):ℝ)+2)*ε/2 + 2*e+s := by
  have hu := tail h hm hn hp hc hr ht
  have hv : monitor T (Y*P) (2*m)-monitor T (X*P) (2*m) ≤ e+s :=
    shift hp (pow_mem h.prob _) fun i j => by linarith only [(hx i j).1]
  have hw : monitor T (X*P) (2*n)-monitor T (Y*P) (2*n) ≤ e :=
    shift hp (pow_mem h.prob _) fun i j => (hx i j).2
  linarith only [hu,hv,hw]

omit [Nonempty V] in
theorem rescale (hk : Regular K c) (Y T : Matrix V V ℝ) (n : ℕ) :
    monitor T (Matrix.of K * Y * normal K c) n =
      c * monitor T (normal K c * Y * normal K c) n := by
  have hv : Matrix.of K = c • normal K c := by
    rw [normal,smul_smul,mul_inv_cancel₀ hk.pos.ne',one_smul]
  rw [monitor,monitor,hv,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,
    smul_eq_mul,mul_div_assoc]

end Diffusion

end Kondo
