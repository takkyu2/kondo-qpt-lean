module

public import Kondo.BitNorm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix.Norms.Operator

namespace Kondo

/-- One physical transfer family for all signed walls, including the exact two-time
first variation and the cost of removing the source on the cut. -/
theorem slab_wall {V : Type} [Fintype V] (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ)
    (g u a : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (ha : 0 < a) :
    let A := H o J g u
    let B := heat ((a/2) • A) 1
    ∃ P : (V → ℝ) → Op V, P 0 = B * B ∧ (∀ f, (P f)ᵀ = P f) ∧
      (∀ v : V → ℝ, HasDerivAt (fun s : ℝ => P (s • v))
        (B * (∑ i, v i • Slab.slab A o a i) * B) 0) ∧
      ∀ (W : Type) [Fintype W] (l r : W → V) (σ : W → ℝ),
        Function.Bijective (Sum.elim l r) → (∀ i, σ i*σ i = 1) →
        (∀ i j, J (r i) (r j) = J (l i) (l j) * (σ i*σ j)) →
        (∀ i j, i ≠ j → J (l i) (r j) = 0) → (∀ i, 0 ≤ η (l i)*σ i*J (l i) (r i)) →
        (∀ i, η (r i) = -η (l i)) → ∀ n : ℕ, n ≠ 0 →
        ∀ (k : W → ℝ) (f b c : V → ℝ),
        (∀ i, f (l i) = b (l i) + k i * (η (l i)*σ i*J (l i) (r i))) →
        (∀ i, f (r i) = c (r i) + k i * (η (l i)*σ i*J (l i) (r i))) →
        (∀ i, b (r i) = -b (l i)) → (∀ i, c (l i) = -c (r i)) →
        trace ((P f)^n)^2 ≤ Real.exp ((n:ℝ)/a^2 * ∑ i, (k i)^2) *
          (trace ((P b)^n) * trace ((P c)^n)) := by
  have hA := H_trans o J g u hj
  refine ⟨Pulse.slabStep o (H o J g u) a, Pulse.normalized_zero o hA a,
    fun _ => Pulse.transfer_symm _ _ _ _, Pulse.normalized_deriv o hA ha, ?_⟩
  intro W _ l r σ h hs hi hm hc he n hn k f b c hl hr hb hq
  have hw : Mirror.Wall J η l r σ := ⟨h,hs,hi,hm,hc,he⟩
  exact Pulse.slab_reflect hw hp ho hj g u ha hn k f b c hl hr hb hq

end Kondo
