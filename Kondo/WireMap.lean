module

public import Kondo.WallField
public import Kondo.Relocate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

variable {V : Type} [Fintype V] {o p : V → ℕ} {θ : V → ℝ}
  (ho : Function.Injective o) (hp : Function.Injective p) (ht : ∀ i, θ i * θ i = 1)

def wire (o p : V → ℕ) (h : ∀ i, θ i * θ i = 1) :=
  invertBy _ (diagonalSign_id o p h)

theorem wire_t (A : Op V) : wire o p ht Aᵀ = (wire o p ht A)ᵀ := by
  let D := diagonal (diagonalSign o p θ)
  change D * Aᵀ * D = (D * A * D)ᵀ
  simp only [D,transpose_mul,diagonal_transpose,Matrix.mul_assoc]

theorem wire_state {ω : Op V →ₗ[ℝ] ℝ} (hw : State ω) :
    State (ω.comp (wire o p ht).toLinearMap) := by
  have h (A : Op V) : ω.comp (wire o p ht).toLinearMap A = ω (wire o p ht A) := rfl
  refine ⟨?_,?_,?_⟩
  · rw [h,map_one,hw.1]
  · intro A
    rw [h,h,wire_t,hw.2.1]
  · intro A
    rw [h,map_mul,wire_t]
    exact hw.2.2 _

theorem wire_twice (A : Op V) : wire o p ht (wire o p ht A) = A := by
  let D := diagonal (diagonalSign o p θ)
  change D * (D * A * D) * D = A
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,show D * D = 1 from diagonalSign_id o p ht,
    one_mul,Matrix.mul_assoc,show D * D = 1 from diagonalSign_id o p ht,mul_one]

theorem wire_min (A : Op V) : minEnergy (wire o p ht A) = minEnergy A := by
  obtain ⟨ω,hw,he⟩ := minEnergy_exists A
  obtain ⟨ρ,hr,hf⟩ := minEnergy_exists (wire o p ht A)
  apply le_antisymm
  · have hh : minEnergy (wire o p ht A) ≤ ω (wire o p ht (wire o p ht A)) :=
      minEnergy_le _ (wire_state ht hw)
    rwa [wire_twice,← he] at hh
  · rw [hf]
    exact minEnergy_le _ (wire_state ht hr)

include ho hp in
theorem wire_c (i : V) (s : Bool) : wire o p ht (c o i s) = θ i • c p i s :=
  wire_place ho hp ht i (lower_odd s)

include ho hp in
theorem wire_even (i : V) {A : Atom} (ha : EvenLocal A) :
    wire o p ht (atSite i A) = atSite i A := by
  have h : wire o p ht (atSite i A) = (1:ℝ) • atSite i A :=
    wire_place ho hp ht i (even_graded ha)
  rwa [one_smul] at h

end Clifford

end Kondo
