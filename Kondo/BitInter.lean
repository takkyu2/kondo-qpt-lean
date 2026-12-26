module

public import Kondo.BitSpace
public import Kondo.BitTrack

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {T U I : Type} [Fintype T] [Fintype U] [Fintype I] [DecidableEq I]
  {l r : U → T} (h : Function.Bijective (Sum.elim l r))
variable {D : Type} [Fintype D] [DecidableEq D] {M : Matrix (I × I) D ℝ}
    {K E F L : Duo I} {A B : Matrix D D ℝ} {d w : T → ℝ}
variable {q : U → ℝ} {C : U → Matrix I I ℝ} {Y : T → Matrix D D ℝ}
  {A₁ A₂ : Matrix I I ℝ}

omit [DecidableEq D] in
theorem frame_letters (hk : K*K = 1) (hd : ∀ j, d j * d j = 1)
    (hl : ∀ i, twin (C i) * K = -(K * twin (C i)))
    (hr : ∀ i, twinR (C i) * K = K * twinR (C i))
    (hL : ∀ i, M * Y (l i) = d (l i) • (K * twin (C i) * M))
    (hR : ∀ i, M * Y (r i) = d (r i) • (K * twinR (C i) * M))
    (x : Bits T) (j : T) :
    emit h C j * frame l r K M x = if x j then 0 else
      (before (sideOrder (swap_sides h)) j x*d j) • (frame l r K M (flip j x) * Y j) := by
  obtain ⟨i,rfl⟩ := h.2 j
  rcases i with i|i
  · simp only [Sum.elim_inl,emit,merge_l]
    apply frame_leg hk (hd _) (hL i) x (mask_odd (hl i) x) (double_left h x i (C i))
    intro _
    rw [before_left (swap_sides h),both_parities h x,← mul_assoc,
      mul_assoc (before _ _ _) (sProd _),sProd_sq,mul_one]
  simp only [Sum.elim_inr,emit,merge_r]
  have hs : twinR (C i) * mask K x = (1:ℝ) • (mask K x * twinR (C i)) := by
    rw [one_smul,mask_even (hr i)]
  apply frame_leg hk (hd _) (hR i) x hs (double_right h x i (C i))
  intro hi
  rw [before_right (swap_sides h) _ _ hi,mul_one]

include h in
theorem unfolded_trace {o : T → ℕ} (ho : Function.Injective o)
    (hm : Mᵀ * M = 1) (hn : M * Mᵀ = 1) (hk : K*K = 1) (ht : Kᵀ = K)
    (hd : ∀ j, d j * d j = 1)
    (hl : ∀ i, twin (C i) * K = -(K * twin (C i)))
    (hr : ∀ i, twinR (C i) * K = K * twinR (C i))
    (hL : ∀ i, M * Y (l i) = d (l i) • (K * twin (C i) * M))
    (hR : ∀ i, M * Y (r i) = d (r i) • (K * twinR (C i) * M))
    (he : drift A₁ A₂ * K = K * drift A₁ A₂)
    (hf : crossing q C * K = -(K * crossing q C))
    (ha : M * A = (drift A₁ A₂ + crossing q C) * M)
    (w : T → ℝ) (t : ℝ) {n : ℕ} (hn' : n ≠ 0) :
    let F := exp (t • (drift (engine (ordering U) A₁ C) (engine (ordering U) A₂ C) +
        ∑ i, channel q C i ⊗ₖ channel q C i)) * seed U I
    trace ((Fᵀ * (ink I (w ∘ l) univ ⊗ₖ ink I (w ∘ r) univ) * F)^n) =
       trace ((transfer o A Y t w)^n) := by
  have htr := physical_trace ho (sideOrder_inj (swap_sides h)) hd
    (frame_orth h hm hk ht) (frame_base he hf ha (tracks h q A₁ A₂ C))
    (frame_letters h hk hd hl hr hL hR) (frame_ink h w K M) t hn'
  simp only [frame_vac hn,middle_emit] at htr
  exact htr

end Pulse

end Kondo
