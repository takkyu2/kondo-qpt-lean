module

public import Kondo.ArcBox

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

variable {ω : Op V →ₗ[ℝ] ℝ} {C : ℝ}

def TimeBound (o : V → ℕ) (J : V → V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) (g a C R : ℝ) :=
    (∀ i j, |crossed ω i j| ≤ C*g) ∧
    (∀ f, dirichlet (H o J g 0) ω (M f) ≤ C*g^2*∑ i, f i^2) ∧
    ∀ i j, |ω (shortSpin (H o J g 0) o g 0 a i * atSite j locZ) - zz ω i j| ≤ R*a

theorem time_estimate (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) (hw : ∀ i, ∑ j, |J i j| ≤ 6)
    (hg : 0 < g) (hg' : g ≤ 1) (ha : 0 < a) (hx : a ≤ 1/512)
    {P R : ℝ} (hc : 0 ≤ C) (hP : 7*P = C) (hR : 450+480*C = R)
    (hs : MixedControl ω o (7*g*P)) (hi : Isotropic ω) :
    TimeBound o J ω g a C R := by
  rw [show 7*g*P = C*g by rw [← hP]; ring] at hs
  unfold TimeBound
  rw [← hR]
  refine ⟨hs.diag, fun f => ?_, Slab.diff_mixed ho hj hd hw hg hg' ha hx hc hs⟩
  exact (hs.slow hi hg J 0 f).trans_eq (by ring)

theorem ground_time (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g a P C R : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hd : ∀ i, J i i = 0) (hw : ∀ i, ∑ j, |J i j| ≤ 6)
    (hg : 0 < g) (hg' : g ≤ 1) (ha : 0 < a) (hx : a ≤ 1/512)
    (hc : 0 ≤ C) (hP : 7*P = C) (hR : 450+480*C = R) (hs : FreeSize J g P)
    (hn : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (ω : Op V →ₗ[ℝ] ℝ) (hq : Ground (H o J g 0) ω) :
    TimeBound o J ω g a C R :=
  time_estimate ho hj hd hw hg hg' ha hx hc hP hR (hs.ground ho hj hp hn hg hq)
    (ground_rotation ho hj hp hn hg le_rfl hq)

theorem grand_time (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g a P C R : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hd : ∀ i, J i i = 0) (hw : ∀ i, ∑ j, |J i j| ≤ 6)
    (hg : 0 < g) (hg' : g ≤ 1) (ha : 0 < a) (hx : a ≤ 1/512)
    (hc : 0 ≤ C) (hP : 7*P = C) (hR : 450+480*C = R) (hs : FreeSize J g P)
    (T : ℝ) (ht : 0 < T) (htd : T ≤ g/2) :
    TimeBound o J (gibbs (H o J g 0) T false) g a C R := by
  refine time_estimate ho hj hd hw hg hg' ha hx hc hP hR ?_ (thermal_rotation _ _ _ _ _ _)
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g 0 hj)
  rw [L.grand_eq ht]
  exact hs.control L ho hj hp hg ht.le htd


theorem honey_time (L : ℕ) (g a : ℝ) (hg : 0 < g) (hg' : g ≤ 1)
    (hv : 1 ≤ ((L:ℝ)+3)*g) (ha : 0 < a) (hx : a ≤ 1/512)
    (ω : Op (Honey L) →ₗ[ℝ] ℝ) (hw : Ground (H (ordering _) (honeyJ L) g 0) ω) :
    TimeBound (ordering _) (honeyJ L) ω g a 1260 605250 := by
  exact ground_time (ordering (Honey L)) (honeyJ L) honeyColor g a 180 1260 605250
    (ordering_injective _) honey_symm (honey_bip L) honey_zero
    (fun i => (honey_abs i).trans_le (by norm_num)) hg hg' ha hx
    (by norm_num) (by norm_num) (by norm_num) (DOS.honey_free_size L hg hv) honey_connected ω hw

end Kondo
