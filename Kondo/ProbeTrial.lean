module

public import Kondo.ProbeBatch
public import Kondo.ProbeSlack
public import Kondo.FinLaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Probe

open Kondo.Flow Polymer

variable {V I : Type} [Fintype V] {A B C D S X P H' : Op V}
  {a b t d k q : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

open Growth
variable {o : V → ℕ} {J : V → V → ℝ} {η f : V → ℝ} {i j : V}
  {g u δ : ℝ} {n m : ℕ} {R U : Finset V}

variable {F : V × V → ℝ} {s : Finset I} {μ : ℝ}

theorem copies (p : Mild o J g u a) (h : Sample J η k U F f)
    (law : FiniteLaw (H o J g u) η) (hw : Ground (H o J g u) ω)
    (hh : Slab.edgesBound o J η g u a μ) (ht : 0 < t) (htk : t*k ≤ 1/300)
    (π : I → Motion J) (hπ : ∀ i j, (π i).sign j = 1) (he : ∀ i x, η ((π i).site x) = η x)
    (hs : spaced (fun i => (enlarged J U n).image (π i).site) s) :
    s.card * (t^2 * test (H o J g u) o a ω (Arrows.source J η F) f) ≤
      rate a * (t^2*s.card*Arrows.cost J F) + μ*Fintype.card V + s.card * drift t k n := by
  have hw' : ω (H o J g u) = minEnergy (H o J g u) := by
    refine le_antisymm ?_ (minEnergy_le _ hw.1.1)
    obtain ⟨ρ,hρ,h0⟩ := minEnergy_exists (H o J g u)
    exact ((law.2 ω hw).1 ρ hρ).1.trans_eq h0.symm
  obtain ⟨d,hi⟩ := law.1
  refine many (n := n) (z := fun i => moved (π i) f) (L := fun i => U.image (π i).site)
    (W := fun i => (enlarged J U n).image (π i).site) p hh
    (fun i => pushed_skew (π i) h.skew) (alone π h hs) ht.le (fun _ _ => h.bound _)
    htk ?_ (fun i => pushed_cost (π i) (hπ i) F) ?_ (fun i => moved_on _ h.rel) ?_ ?_
    (fun _ hi _ hj hne => apart π hs hi hj hne) hw.1.1 hw' ?_
  · intro i
    rw [pushed_source _ (hπ i) (he i),moved_size]
    exact h.mass
  · intro i
    rw [moved_size]
    exact h.size
  · intro i
    exact (Nat.cast_le.mpr card_image_le).trans h.width
  · intro i
    rw [pushed_source _ (hπ i) (he i)]
    exact expanded _ (hπ i) h.source n
  intro i
  rw [pushed_source _ (hπ i) (he i)]
  exact moves_test _ p (hπ i) hi hw _ _

end Probe

end Kondo
