module

public import Kondo.WalkKernel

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
theorem regulate [Nonempty V] {E : Type} [Nonempty E] [Fintype E] {next : V → E → V}
    (h : Shell J next) (hr : 0 < r) (hd : 0 < Infra.count (freeK J r)) :
    Regular (freeK J r) (value (freeK J r)) := by
  have hw (i j : V) : ∑ k, freeK J r i k = ∑ k, freeK J r j k := by
    obtain ⟨m,hm⟩ := h.nodes i j
    rw [← hm,← Equiv.sum_comp m.site (freeK J r (m.site i))]
    simp only [Mirror.cov_kernel m.site h.refl h.refl m.sq m.hop hr]
  have he (i : V) : ∑ j, freeK J r i j = value (freeK J r) := by
    rw [value,eq_div_iff (by positivity),mul_comm,← nsmul_eq_mul,← card_univ,← sum_const]
    exact sum_congr rfl fun j _ => hw i j
  have hn := Mirror.freeK_nn h.refl hr
  exact ⟨positive hn he hd,hn,DOS.kernel_symmetric h.refl _,he⟩

end Diffusion

end Kondo
