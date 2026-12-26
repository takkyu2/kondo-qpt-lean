module

public import Kondo.CellLimit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

namespace Plane

variable {I V : Type} [Fintype I] [Fintype V] {g d c : ℝ}

theorem extend_zero {M : Type} [AddCommMonoid M] {p : I → V}
    (hp : Function.Injective p) (f : I → ℝ) (k : V → ℝ → M) (h : ∀ i, k i 0 = 0) :
    ∑ x, k (p x) (f x) = ∑ i, k i (Function.extend p f 0 i) := by
  apply Fintype.sum_of_injective p hp
  · intro i hi
    rw [Function.extend_apply' _ _ i hi]
    exact h i
  intro i
  rw [hp.extend_apply]

theorem profile {ω : Op V →ₗ[ℝ] ℝ} (h : LocalResponse ω c g d)
    {p : I → V} (hp : Function.Injective p) (f : I → ℝ) :
    4*d*cov (zz ω) f p p ≤ g * ∑ i, f i ^ 2 := by
  have hn := extend_zero hp f (fun _ r => r^2) (by simp)
  have hm := extend_zero hp f (fun i r => r • atSite i locZ) (by simp)
  have ht := (h.2 (Function.extend p f 0)).2
  rw [M,← hm,← hn] at ht
  have hs : ω ((∑ i, f i • atSite (p i) locZ) * (∑ i, f i • atSite (p i) locZ)) =
      cov (zz ω) f p p := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum,map_sum,cov,zz]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]
  rw [hs] at ht
  exact ht

omit [Fintype V] in
theorem profile_limit {B : ℕ → Type} [∀ n, Fintype (B n)] {π : ∀ n, V → B n}
    {A : ∀ n, Op (B n)} {W : V → V → ℝ}
    (hinj : ∀ i j, i ≠ j → ∀ᶠ n in atTop, π n i ≠ π n j)
    (h : ∀ n ω, Ground (A n) ω → LocalResponse ω c g d)
    (hw : SpinLimit B π A W) {p : I → V} (hp : Function.Injective p) (f : I → ℝ) :
    4*d*cov W f p p ≤ g * ∑ i, f i ^ 2 := by
  obtain ⟨ω,φ,hω,hφ,hl⟩ := hw
  have ht := tendsto_finsetSum univ fun i _ =>
    tendsto_finsetSum univ fun j _ => (hl (p i) (p j)).const_mul (f i * f j)
  apply le_of_tendsto (ht.const_mul (4*d))
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_injective hinj (univ.image p))]
    with n hn
  have hh : Function.Injective (π (φ n) ∘ p) := by
    intro i j he
    exact hp (hn (mem_image_of_mem _ (mem_univ _)) (mem_image_of_mem _ (mem_univ _)) he)
  exact profile (h _ _ (hω (φ n))) hh f

theorem points_inj (R : ℕ) : Function.Injective (points R 0) := by
  rintro ⟨a,s⟩ ⟨b,t⟩
  simp [points,and_comm]

theorem weight_norm (R : ℕ) : (∑ i, weights R i ^ 2) = (R:ℝ)^2 / 2 := by
  have hw (i) : weights R i ^ 2 = 1/4 := by
    unfold weights honeySign
    split <;> norm_num
  simp only [hw,sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_coe,
    size,Fintype.card_bool,Nat.cast_mul,Nat.cast_pow]
  norm_num
  ring

end Plane

end Kondo
