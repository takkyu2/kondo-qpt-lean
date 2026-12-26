module

public import Kondo.WalkEnd
public import Kondo.WalkCommute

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

theorem terminal (hw : State ω) (η : V → ℝ) (hk : Regular K (value K))
    (hs : Tᵀ = T) (ht : Commute (T^2) (normal K (value K))) (n : ℕ) :
    corr T K η ω (2*n) ≤ monitor T (spin η ω) (2*(2*n)) := by
  have hp := mem_doublyStochastic_iff_sum.mp hk.prob
  have hc : Commute (T^(2*n)) (normal K (value K)) := by rw [pow_mul]; exact ht.pow_left n
  have he := reduce hw η hk.trans (show (T^(2*n))ᵀ = T^(2*n) by rw [transpose_pow,hs])
    hc hp.1 hp.2.1
  rw [← pow_add,← two_mul] at he
  exact div_le_div_of_nonneg_right he (by positivity)

theorem reach_max (h : Graph J η T) (hr : Return T n) (i j : V) :
    (T^(2*n)) i j ≤ Trinomial.back n := by
  have ha : 0 ≤ (packet T n i-packet T n j) ⬝ᵥ (packet T n i-packet T n j) :=
    sum_nonneg fun k _ => mul_self_nonneg _
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,h.norm,h.norm,
    dotProduct_comm (packet T n j),hr,hr] at ha
  have hv : packet T n i ⬝ᵥ packet T n j = (T^(2*n)) i j := by
    have he : (T^n)ᵀ = T^n := by rw [transpose_pow,h.sym]
    rw [two_mul,pow_add]
    exact (show packet T n i ⬝ᵥ packet T n j = ((T^n)ᵀ*T^n) i j by rfl).trans (by rw [he])
  rw [hv] at ha
  linarith only [ha]

end Diffusion

end Kondo
