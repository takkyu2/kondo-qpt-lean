module

public import Kondo.WallField

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

open Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {J : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  (hw : Wall J η l r σ) (hp : bipartite J η)

theorem reshape_pair (v w : Config V → ℝ) :
    pair (reshape hw hp v) (reshape hw hp w) = v ⬝ᵥ w :=
  turn_pair hw.sides (t := fun i => η (l i)*σ i) (mirror_sign hw hp) v w

theorem dots (hj : ∀ i j, J i j = J j i) (g u : ℝ) (f k : V → ℝ)
    (v : Config V → ℝ) :
    let A := field (ordering W) (partJ J l) g u (f ∘ l) (k ∘ l)
    let B := field (ordering W) (partJ J l) g u (-(f ∘ r)) (-(k ∘ r))
    v ⬝ᵥ field (priority hw.sides) J g u f k *ᵥ v =
      pair (reshape hw hp v) (act (wallJ J η l r σ) A B (reshape hw hp v)) := by
  rw [← reshape_pair hw hp,field_eq hw hp hj]

def copy (l r : W → V) (f a b : V → ℝ) : Prop :=
  a ∘ l = f ∘ l ∧ -(a ∘ r) = f ∘ l ∧ b ∘ l = -(f ∘ r) ∧ -(b ∘ r) = -(f ∘ r)

include hp in
theorem exchange (hj : ∀ i j, J i j = J j i) (g u : ℝ)
    {f k a b p q : V → ℝ} (hf : copy l r f a b) (hk : copy l r k p q) :
    minEnergy (field (priority hw.sides) J g u a p) +
      minEnergy (field (priority hw.sides) J g u b q) ≤
      2 * minEnergy (field (priority hw.sides) J g u f k) := by
  obtain ⟨v,hv,he⟩ := Mirror.min_vector (field_symm (priority hw.sides) hj g u f k)
  obtain ⟨P,Q,h⟩ := polar_exists (reshape hw hp v)
  obtain ⟨x,rfl⟩ := (reshape hw hp).surjective P
  obtain ⟨y,rfl⟩ := (reshape hw hp).surjective Q
  obtain ⟨hx,hy⟩ := h.norms
  simp only [reshape_pair,hv] at hx hy
  rw [← he]
  apply le_trans (add_le_add (Mirror.test_vector _ hx) (Mirror.test_vector _ hy))
  rw [dots hw hp hj,dots hw hp hj,dots hw hp hj]
  simp only [hf.1,hf.2.1,hf.2.2.1,hf.2.2.2,hk.1,hk.2.1,hk.2.2.1,hk.2.2.2]
  exact split_energy h hw.cut _ _

end Clifford

end Kondo
