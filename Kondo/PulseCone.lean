module

public import Kondo.PulseFlow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology Set NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi

variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype T]

omit [DecidableEq I] in
theorem closed : IsClosed {F : A → A → Duo I | Choi.Good F} := by
  apply isClosed_of_closure_subset
  intro x hx
  let s := {F : A → A → Duo I | Choi.Good F}
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hy : Tendsto id (𝓝[s] x) (𝓝 x) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact good_limit (G := id) (s := 𝓝[s] x) (eventually_mem_set.mpr self_mem_nhdsWithin)
    (fun a b => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hy a) b)

theorem good_step (L : A → Matrix I I ℝ) (J : T → Matrix I I ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    Choi.Good (fun a b => exp (s • (drift (L a) (L b) + ∑ i, J i ⊗ₖ J i))) := by
  have h : Choi.Good (fun _ _ : A => ∑ i, J i ⊗ₖ J i) :=
    Choi.Good.sum (A := fun i _ _ => J i ⊗ₖ J i) univ (fun i => single (fun _ => J i))
  have e (a b : A) : s • (drift (L a) (L b) + ∑ i, J i ⊗ₖ J i) =
      s • (∑ i, J i ⊗ₖ J i) + drift (s • L a) (s • L b) := by
    rw [add_comm,smul_add]
    simp only [drift,smul_kronecker,kronecker_smul,smul_add]
  simp_rw [e]
  exact drift_exp (h.scale hs) (fun a => s • L a)

end Pulse

end Kondo
