module

public import Kondo.JointMin
public import Kondo.Rates

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

theorem rkky_shift (o : V → ℕ) (J K : V → V → ℝ) (η : V → ℝ)
    (g u : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hg : 0 < g) (hu : 0 ≤ u)
    (U : Matrix V V ℝ) (e : V → ℝ) (hE : FreeModes J U e)
    (p : ℝ → ℝ) (hr : RateBound J K η g u U e p)
    (r : ℝ) (ht : r ∈ Set.Icc 0 (g^2)) :
    |minEnergy (H o J g u + (r-g^2) • rkky K η) -
      (minEnergy (H o J 0 u) + r * minEnergy (rkky K η))| ≤ p g - p 0 := by
  have hv := hr.vary ho hj hp hg hu hE ht
  obtain ⟨v,hv0,h1,h2⟩ := Fold.joint_min ho hj hp u (rkky_trans K η)
    (Fold.ActsSpin.on_rkky o hp.1 K)
  rw [Path.parabola,H_linear,Path.parabola,zero_smul,add_zero,
    show r - (0:ℝ)^2 = r by ring,sum_min_of_joint ht.1 hv0 h1 h2] at hv
  exact hv

theorem rkky_near (o : V → ℕ) (J K : V → V → ℝ) (η : V → ℝ)
    (g u : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hg : 0 < g) (hu : 0 ≤ u)
    (U : Matrix V V ℝ) (e : V → ℝ) (hE : FreeModes J U e)
    (p : ℝ → ℝ) (hr : RateBound J K η g u U e p)
    (ω : Op V →ₗ[ℝ] ℝ) (hw : State ω) (q : ℝ)
    (hq : ω (H o J g u) ≤ minEnergy (H o J g u) + q) :
    g^2 * (ω (rkky K η) - minEnergy (rkky K η)) ≤ 2 * (p g - p 0) + q := by
  rw [← H_linear] at hq
  have hh := Path.compare (H o J 0 u) (total V exchange) (rkky K η) g (p g - p 0)
    (hr.vary ho hj hp hg hu hE (Set.right_mem_Icc.mpr (sq_nonneg g)))
    (hr.vary ho hj hp hg hu hE (Set.left_mem_Icc.mpr (sq_nonneg g))) ω hw q hq
  rw [Fold.separate ho hj hp u K g] at hh
  linarith

theorem ground_minEnergy (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) {ω : Op V →ₗ[ℝ] ℝ} (hw : Ground (H o J g u) ω) :
    minEnergy (H o J g u) = ω (H o J g u) := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u hj)
  rw [L.eq_min,L.at_zero (bipartite_finite o J η g u ho hj hp hc hg hu) hw]

theorem rkky_ground (o : V → ℕ) (J K : V → V → ℝ) (η : V → ℝ)
    (g u : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u)
    (U : Matrix V V ℝ) (e : V → ℝ) (hE : FreeModes J U e)
    (p : ℝ → ℝ) (hr : RateBound J K η g u U e p)
    (ω : Op V →ₗ[ℝ] ℝ) (hw : Ground (H o J g u) ω) :
    0 ≤ ω (rkky K η) - minEnergy (rkky K η) ∧
    ω (rkky K η) - minEnergy (rkky K η) ≤ 2 * (p g - p 0) / g^2 := by
  refine ⟨sub_nonneg.mpr (minEnergy_le _ hw.1.1),?_⟩
  rw [le_div_iff₀ (by positivity),mul_comm]
  have h := rkky_near o J K η g u ho hj hp hg hu U e hE p hr ω hw.1.1 0
    (by rw [ground_minEnergy ho hj hp hc hg hu hw,add_zero])
  rwa [add_zero] at h

end Kondo
