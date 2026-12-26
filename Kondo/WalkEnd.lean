module

public import Kondo.WalkClosed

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

theorem reduce (hw : State ω) (η : V → ℝ) (hp : Pᵀ = P) (hT : Tᵀ = T)
    (hc : Commute T P) (hn : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1) :
    trace (T*T*(P*spin η ω*P)) ≤ trace (T*T*spin η ω) := by
  have hu := trace_max (mul_mem (symmetric_prob hp hn hr) (symmetric_prob hp hn hr))
    (diagonal_max hw T η) (by rw [transpose_mul,hp])
  rw [hT] at hu
  rw [← Matrix.mul_assoc _ _ T,trace_mul_comm _ T,trace_mul_comm _ T] at hu
  have he : T*(P*P*(T*spin η ω)) = P*(T*T*(P*spin η ω)) := by
    simp only [← Matrix.mul_assoc]
    rw [hc.eq,Matrix.mul_assoc _ P T,← hc.eq]
    simp only [Matrix.mul_assoc]
  rw [he] at hu
  rw [Matrix.mul_assoc P (spin η ω) P,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm _ P]
  simpa only [Matrix.mul_assoc] using hu

end Diffusion

end Kondo
