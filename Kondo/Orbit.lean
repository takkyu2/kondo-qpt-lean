module

public import Kondo.Motion

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V D : Type} [Fintype D]

/-- The energy estimates use a simple edge orbit. Gauge signs are allowed. -/
structure Shell (J : V → V → ℝ) (next : V → D → V) : Prop where
  refl : ∀ i j, J i j = J j i
  noLoop : ∀ i, J i i = 0
  simple : ∀ i, Function.Injective (next i)
  unit : ∀ i a, |J i (next i a)| = 1
  cover : ∀ i j, J i j ≠ 0 → ∃ a, next i a = j
  transit : ∀ i j a b, ∃ f : Motion J, f.site i = j ∧ f.site (next i a) = next j b

def signedBondMotion (next : V → D → V) (w : V → D → ℝ) (σ : Equiv.Perm V)
    (τ : Equiv.Perm D) (θ : V → ℝ) (hθ : ∀ i, θ i * θ i = 1)
    (hn : ∀ i a, next (σ i) (τ a) = σ (next i a))
    (hw : ∀ i a, w (σ i) (τ a) = w i a * (θ i * θ (next i a))) :
    Motion (bonds next w) where
  site := σ
  sign := θ
  sq := hθ
  hop i j := by
    unfold bonds
    rw [← Equiv.sum_comp τ (fun a => if next (σ i) a = σ j then w (σ i) a else 0),
      Finset.sum_mul]
    exact sum_congr rfl fun a _ => by
      by_cases h : next i a = j <;> simp [hn,σ.injective.eq_iff,h,hw]

theorem bonds_cover (next : V → D → V) (w : V → D → ℝ) (i j : V)
    (h : bonds next w i j ≠ 0) : ∃ a, next i a = j := by
  by_contra! hf
  exact h (by simp [bonds,hf])

variable {J : V → V → ℝ} {next : V → D → V}

omit [Fintype D] in
theorem transitive_at (p : V) (a : D)
    (h : ∀ i b, ∃ f : Motion J, f.site i = p ∧ f.site (next i b) = next p a)
    (i j : V) (u v : D) :
    ∃ f : Motion J, f.site i = j ∧ f.site (next i u) = next j v := by
  obtain ⟨f,hf,hu⟩ := h i u
  obtain ⟨g,hg,hv⟩ := h j v
  refine ⟨f.trans g.symm,?_,?_⟩
  · change g.site.symm (f.site i) = j
    rw [hf,← hg,Equiv.symm_apply_apply]
  · change g.site.symm (f.site (next i u)) = _
    rw [hu,← hv,Equiv.symm_apply_apply]

omit [Fintype D] in
theorem Shell.nodes [Nonempty D] (h : Shell J next) (i j : V) :
    ∃ f : Motion J, f.site i = j := by
  obtain ⟨a⟩ := ‹Nonempty D›
  obtain ⟨f,hf,_⟩ := h.transit i j a a
  exact ⟨f,hf⟩

omit [Fintype D] in
theorem Shell.ne (h : Shell J next) (i : V) (a : D) : next i a ≠ i := by
  have he := h.unit i a
  intro hf
  simp [hf,h.noLoop] at he

theorem Shell.row [Fintype V] (h : Shell J next) (i : V) (F : V → ℝ) :
    ∑ j, |J i j| * F j = ∑ a, F (next i a) := by
  rw [← sum_subset (subset_univ (univ.image (next i)))]
  · rw [sum_image (h.simple i).injOn]
    simp [h.unit]
  · intro j _ hj
    have he : J i j = 0 := by
      by_contra hn
      obtain ⟨a,ha⟩ := h.cover _ _ hn
      exact hj (mem_image.mpr ⟨a,mem_univ _,ha⟩)
    simp [he]

theorem Shell.abs [Fintype V] (h : Shell J next) (i : V) :
    ∑ j, |J i j| = (Fintype.card D : ℝ) := by simpa using h.row i (fun _ => 1)

end Kondo
