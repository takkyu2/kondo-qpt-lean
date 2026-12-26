module

public import Kondo.FixedRate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

theorem rkky_comparison (o : V → ℕ) (J K : V → V → ℝ) (η : V → ℝ)
    (g u b ρ d : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) (hb : 0 ≤ b) (hd : 0 < d)
    (U : Matrix V V ℝ) (e : V → ℝ) (hE : FreeModes J U e)
    (ω : Op V →ₗ[ℝ] ℝ) (hw : Ground (H o J g u) ω) :
    |minEnergy (H o J g u) - (minEnergy (H o J 0 u) + g^2 * minEnergy (rkky K η))| ≤
      g * basicRate J K η g u b ρ d U e ∧
    0 ≤ ω (rkky K η) - minEnergy (rkky K η) ∧
    ω (rkky K η) - minEnergy (rkky K η) ≤ 2 * basicRate J K η g u b ρ d U e / g := by
  obtain ⟨p,hr,he⟩ := basic_rate J K η g u b ρ d U e hb hd
  have h1 := rkky_shift o J K η g u ho hj hp hg hu U e hE p hr (g^2)
    (Set.right_mem_Icc.mpr (sq_nonneg g))
  have h2 := rkky_ground o J K η g u ho hj hp hc hg hu U e hE p hr ω hw
  rw [sub_self,zero_smul,add_zero,he] at h1
  rw [he] at h2
  refine ⟨h1,h2.1,h2.2.trans_eq ?_⟩
  field_simp

end Kondo
