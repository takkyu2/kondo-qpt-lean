module

public import Kondo.ConeFinal
public import Kondo.DuoAnti

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

theorem view_motion {x : ℝ} (hA : Aᵀ = A) (o : V → ℕ) (i : Label V) (b : Bool)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t) (hb : t ≤ 1/1024) :
    ∃ (j : Label V) (s : ℝ), j.1 = i.1 ∧ |s| ≤ 1/1024 ∧
      view b (moving (-A) (leg o) t i x) = Slab.motion A (leg o j) s := by
  have h : |x*t| ≤ 1/1024 := by
    rw [abs_of_nonneg (mul_nonneg hx.1 ht)]
    exact (mul_le_of_le_one_left ht hx.2).trans hb
  cases b
  · exact ⟨i,-(x*t),rfl,by rw [abs_neg];exact h,moving_eq _ _ _ _ _⟩
  exact ⟨invertLeg i,x*t,rfl,h,moving_t hA o t x i⟩

theorem view_control (hA : Aᵀ = A) (o : V → ℕ) (ht : 0 ≤ t) (hb : t ≤ 1/1024)
    (ha : ∀ x y : ℝ, |x| ≤ 1/1024 → |y| ≤ 1/1024 → ∀ i j,
      Cap (anti (Slab.motion A (leg o i) x) (Slab.motion A (leg o j) y)) (fare J i.1 j.1))
    (i j : Label V) : pairControl (-A) (leg o) t i j (fare J i.1 j.1) := by
  intro s hs r hr b c
  obtain ⟨i',x,hi,hx,h1⟩ := view_motion hA o i b hs ht hb
  obtain ⟨j',y,hj,hy,h2⟩ := view_motion hA o j c hr ht hb
  rw [h1,h2,← hi,← hj]
  exact ha x y hx hy i' j'

end Pulse

end Kondo
