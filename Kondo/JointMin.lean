module

public import Kondo.EigenMin
public import Kondo.OnSpin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

namespace Fold

variable {v w : Config V → ℝ} {i j : V} {s t p q : Bits V}

theorem wave_entry_ne (o : V → ℕ) (hp : ∀ i, η i * η i = 1) (h : v ≠ 0) :
    ∃ s p q, wave o η v s p q ≠ 0 := by
  by_contra! hn
  apply h
  apply wave_inj hp o
  rw [map_zero]
  ext s p q
  exact hn s p q

theorem joint_min (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (u : ℝ) (hs : Bᵀ = B) (hb : ActsSpin o η B) :
    ∃ v : Config V → ℝ, v ≠ 0 ∧
      H o J 0 u *ᵥ v = minEnergy (H o J 0 u) • v ∧ B *ᵥ v = minEnergy B • v := by
  obtain ⟨x,hx,he⟩ := min_vector (H_trans o J 0 u hj)
  obtain ⟨y,hy,hr⟩ := min_vector hs
  obtain ⟨s,c,d,hc⟩ := wave_entry_ne o hp.1 hx
  obtain ⟨t,p,q,ht⟩ := wave_entry_ne o hp.1 hy
  let z := join o η (freeze s p q (wave o η x) (wave o η y))
  have hz : wave o η z = freeze s p q (wave o η x) (wave o η y) := wave_join hp.1 _ _
  refine ⟨z,?_,?_,?_⟩
  · intro h
    have hh : wave o η z t c d ≠ 0 := by
      rw [hz,freeze,Matrix.smul_apply,smul_eq_mul]
      exact mul_ne_zero ht hc
    simp [h] at hh
  · apply wave_inj hp.1 o
    rw [wave_H ho hp,map_smul,hz,freeze_action,← wave_H ho hp,he,map_smul]
    funext r
    simp only [freeze,Pi.smul_apply,smul_smul]
    rw [mul_comm]
  apply wave_inj hp.1 o
  rw [hb s p q x y z hz,hr,map_smul,map_smul,hz]
  funext r
  simp only [freeze,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_smul]

theorem separate (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (u : ℝ) (K : V → V → ℝ) (g : ℝ) :
    minEnergy (H o J 0 u + g^2 • rkky K η) =
      minEnergy (H o J 0 u) + g^2 * minEnergy (rkky K η) := by
  obtain ⟨v,hv,h1,h2⟩ := joint_min ho hj hp u (rkky_trans K η) (ActsSpin.on_rkky o hp.1 K)
  exact sum_min_of_joint (sq_nonneg _) hv h1 h2

end Fold

end Kondo
