module

public import Kondo.TightLeg

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {g ℓ s : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

open Levels DOS

variable {T R : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

def MixedLaw (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g C D : ℝ)
    (ω : Op V →ₗ[ℝ] ℝ) :=
  PointwiseExchange ω J η g ∧ (∀ i j, |crossed ω i j| ≤ C*g) ∧
  (∀ f, dirichlet (H o J g 0) ω (M f) ≤ C*g^2*∑ i, f i^2) ∧
  ∀ a : ℝ, 0 ≤ a → a ≤ 1/((256:ℕ):ℝ) → ∀ i j,
    |ω (Slab.slab (H o J g 0) o a i * atSite j locZ) -
      (crossed ω i j + (a*g/((8:ℕ):ℝ))*zz ω i j)| ≤ D*g*a^2

variable {C D r z : ℝ}

theorem DOS.WeakBox.mixed (h : WeakBox J g ℓ) (L : Levels (H o J g 0))
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hd : ∀ i, J i i = 0) (hz : 0 ≤ z)
    (hw : ∀ i, ∑ j, |J i j| ≤ z) (hr : 2*z+3*g/4 ≤ r)
    (ht : 0 ≤ T) (ht' : T ≤ g/40) (hk : ∀ i, kernelNorm J (g/20) i ≤ R)
    (hc : 0 ≤ C) (hC : R/4+0.02606*0.00008 ≤ C) (hf : Slab.FeeBound r z C D) :
    MixedLaw o J η g C D (L.equilibrium T) := by
  obtain ⟨U,e,hE⟩ := modes_exist J hj
  have hg := h.pos
  have hs := h.legs hE hj hp ht' hk
  have hu : g*(R/4+0.02606*exchangeErrorScale g) ≤ C*g := by
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (by linarith only [hC,h.error_le]) hg.le
  have hm := (hs.control L ho hj hp hg.le le_rfl ht).larger hu
  have hi : Isotropic (L.equilibrium T) := L.central T (plus_H _ _ _ _)
  refine ⟨h.pointwise L hE ho hj hp ht ht',hm.diag,fun f => ?_,fun a ha hx i j => ?_⟩
  · exact (hm.slow hi hg J 0 f).trans_eq (by ring)
  rw [Nat.cast_ofNat] at hx ⊢
  have hv := hf g a hg ha hx
  have he := Slab.mixed_slope ho hj hd hz hw hg le_rfl (r := r) (by linarith) ha hv.1
    hm.1 j (mul_nonneg hc hg.le) (hm.2.1 j) (hm.2.2 j) i
  simpa only [mul_zero,zero_div,sub_zero,one_mul] using he.trans hv.2

def MixedBox (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g C D : ℝ) :=
  (∀ ω, Ground (H o J g 0) ω → MixedLaw o J η g C D ω) ∧
  ∀ T : ℝ, 0 < T → T ≤ g/((40:ℕ):ℝ) →
    MixedLaw o J η g C D (gibbs (H o J g 0) T false)

theorem DOS.WeakBox.mixed_box (h : WeakBox J g ℓ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hn : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hd : ∀ i, J i i = 0) (hz : 0 ≤ z)
    (hw : ∀ i, ∑ j, |J i j| ≤ z) (hr : 2*z+3*g/4 ≤ r)
    (hk : ∀ i, kernelNorm J (g/20) i ≤ R)
    (hc : 0 ≤ C) (hC : R/4+0.02606*0.00008 ≤ C) (hf : Slab.FeeBound r z C D) :
    MixedBox o J η g C D := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g 0 hj)
  constructor
  · intro ω hw'
    rw [← L.at_zero (bipartite_finite o J η g 0 ho hj hp hn h.pos le_rfl) hw']
    exact h.mixed L ho hj hp hd hz hw hr le_rfl (by have := h.pos; positivity) hk hc hC hf
  intro T ht ht'
  rw [L.grand_eq ht]
  rw [Nat.cast_ofNat] at ht'
  exact h.mixed L ho hj hp hd hz hw hr ht.le ht' hk hc hC hf

end Kondo
