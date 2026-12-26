module

public import Kondo.WalkLocal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Diffusion

open Real Trinomial

variable {V : Type} [Fintype V] [dv : DecidableEq V] {J K : V → V → ℝ} {η f v w : V → ℝ}
  {T B P X Y : Matrix V V ℝ} {o : V → ℕ} {ω : Op V →ₗ[ℝ] ℝ}
  {a g C D ε k e r s t c : ℝ} {n m L : ℕ} {i j : V}

def scaled (A : Op V) (o : V → ℕ) (a g : ℝ) (η : V → ℝ)
    (ω : Op V →ₗ[ℝ] ℝ) : Matrix V V ℝ := g⁻¹ • signal A o a η ω

theorem Graph.tested {A : Op V} (h : Graph J η T)
    (ha : 0 < a) (hg : 0 < g) (hc : 0 ≤ C) (hε : 0 < ε)
    (hd : ∀ f, dirichlet A ω (M f) ≤ C*g^2*∑ i, f i ^ 2)
    (hu : Slab.localMixed o J η A a (size n) ((g*ε)^2) ω) :
    Tested J T (scaled A o a g η ω) n (price a C) ε := by
  intro i v ht P hp
  apply move hp
  intro σ
  obtain ⟨U,hs⟩ := h.sample ht σ
  have hv := Probe.local_iff.mp hu _ _ _ hs
  rw [h.source,h.amount] at hv
  have he := hd (fun i => η i*v (σ i))
  rw [h.square] at he
  have hr := root_bound ha hg hc (h.energy_nn v)
    (show 0 ≤ (v ⬝ᵥ v) from sum_nonneg fun j _ => mul_self_nonneg _) he hv hε
  rw [scaled,mixed,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,abs_mul,
    abs_inv,abs_of_pos hg,inv_mul_le_iff₀ hg]
  change |mixed (signal A o a η ω) ((1-T) *ᵥ v) (v ∘ σ)| ≤ _
  rw [detect,abs_neg]
  have hi := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i = j))
  subst dv
  exact hr

end Diffusion

end Kondo
