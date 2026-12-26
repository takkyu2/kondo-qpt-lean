module

public import Kondo.CoarseLeg

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {g u d s m k b T : ℝ} {A : Op V} {ω : Op V →ₗ[ℝ] ℝ}

variable {P : ℝ}

def FreeSize (J : V → V → ℝ) (g P : ℝ) :=
  ∀ i, g*qSq J i g ≤ P ∧ kernelNorm J g i ≤ P

theorem FreeSize.loose (h : FreeSize J g P) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hg : 0 < g) (i : V) :
    legBudget J g 0 g g g 2 i ≤ 7*g*P := by
  have hk : 0 ≤ kernelNorm J g i :=
    sum_nonneg fun _ _ => (cutoff_kernel hj hp hg).2.1 _ _
  have h1 := mul_le_mul_of_nonneg_left (h i).1 hg.le
  have h2 := mul_le_mul_of_nonneg_left (h i).2 hg.le
  have ht := mul_le_mul_of_nonneg_left (scaled_tail hj hg i) hg.le
  have hs : Real.sqrt 2 ≤ 3/2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hu := mul_le_mul_of_nonneg_right hs (mul_nonneg hg.le hk)
  simp only [legBudget,lossR,lowLoss,Nat.cast_ofNat]
  linarith only [h1,h2,ht,hu,mul_nonneg hg.le hk]

theorem FreeSize.control (h : FreeSize J g P)
    (L : Levels (H o J g 0)) (ho : Function.Injective o)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hg : 0 < g) (ht : 0 ≤ T) (htd : T ≤ g/2) :
    MixedControl (L.equilibrium T) o (7*g*P) := by
  obtain ⟨U,e,hE⟩ := modes_exist J hj
  have hd : BandTest J g 0 T U e g 0 0 g g 2 (7*g*P) := by
    refine ⟨hE,hg,htd,le_rfl,by simp,?_,(fun i => Flow.loose_band hE i g),
      h.loose hj hp hg⟩
    simp only [ForceChoice,Nat.cast_ofNat]
    exact Or.inl ⟨by linarith, by linarith⟩
  exact hd.control L ho hj hp hg.le le_rfl ht

theorem FreeSize.ground (h : FreeSize J g P)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hw : Ground (H o J g 0) ω) : MixedControl ω o (7*g*P) := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g 0 hj)
  have hh := h.control L ho hj hp hg le_rfl (half_pos hg).le
  rwa [L.at_zero (bipartite_finite o J η g 0 ho hj hp hc hg le_rfl) hw] at hh

end Kondo
