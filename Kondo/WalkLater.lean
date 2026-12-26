module

public import Kondo.WalkTests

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

theorem box_tests (hg : 0 < g) (hl : g ≤ 1/2^22) (ha : 0 < a) (ht : a ≤ 1/256)
    (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ ω, Ground (H (ordering _) (honeyJ L) g 0) ω →
      ∀ l ≤ n, Slab.localMixed (ordering _) (honeyJ L) honeyColor
        (H (ordering _) (honeyJ L) g 0) a (size l) ((g*ε)^2) ω := by
  have he (l : ℕ) :
      ∀ᶠ L : ℕ in atTop, ∀ ω, Ground (H (ordering _) (honeyJ L) g 0) ω →
        Slab.localMixed (ordering _) (honeyJ L) honeyColor
          (H (ordering _) (honeyJ L) g 0) a (size l) ((g*ε)^2) ω := by
    obtain ⟨N,hN⟩ := honey_mixed g 0 a (size l) ((g*ε)^2) hg le_rfl (by linarith)
      ha ht (lt_of_lt_of_le (by norm_num) (size_floor l)) (by positivity)
    exact (eventually_ge_atTop N).mono fun L h => hN L h
  have hu := (Filter.eventually_all_finset (Iic n)).mpr (fun i _ => he i)
  filter_upwards [hu] with L h ω hw l hl'
  exact h l (mem_Iic.mpr hl') ω hw

end Diffusion

end Kondo
