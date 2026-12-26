module

public import Kondo.TimeOrder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Pulse Kondo.Flow MeasureTheory

variable {T : Type} [DecidableEq T] {o : T → ℕ} {S R : Finset T} {i : T}
variable {V : Type} [Fintype V] {C D : T → ℝ → Op V} {X : Op V}

theorem ordered_cap (o : T → ℕ) (hc : ∀ i, Continuous (C i)) {w : T → ℝ}
    (hb : ∀ i, ∀ s ∈ Set.Icc (0:ℝ) 1, Cap (C i s) (w i)) (S : Finset T) :
    ∀ t ∈ Set.Icc (0:ℝ) 1,
      Cap (ordered o C S t) ((1-t)^S.card * ∏ i ∈ S, w i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro t ht
    by_cases he : S = ∅
    · subst S
      simp only [ordered_empty,card_empty,pow_zero,prod_empty,mul_one]
      exact ⟨zero_le_one,by simp⟩
    let cost := ∏ i ∈ S, w i
    let price := fun s : ℝ => S.card * (1-s)^(S.card-1) * cost
    have hd (s : ℝ) : HasDerivAt (fun x : ℝ => (1-x)^S.card * cost) (-price s) s := by
      simpa [price] using! (((hasDerivAt_id' s).const_sub 1).pow S.card).mul_const cost
    have hc0 : 0 ≤ cost := prod_nonneg fun i _ =>
      (hb i _ (Set.left_mem_Icc.mpr zero_le_one)).1
    refine strip_major (I := Config V) (F := ordered o C S) (G := fun s => -flux o C S s)
      (b := fun s => (1-s)^S.card * cost) (c := price) (ordered_deriv hc o S) (by simp [he]) hd
      (by simp [he]) ?_ ht (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) hc0)
    intro s hs
    have hu := Cap.sum S (X := fun i => lead o S i •
        (C i s * ordered o C (S.erase i) s))
      (k := fun _ => (1-s)^(S.card-1) * cost) (fun i hi => by
        have h := ((hb i s hs).mul (ih _ (erase_ssubset hi) s hs)).scale (lead o S i)
        rw [lead_abs,one_mul,card_erase_of_mem hi] at h
        unfold cost
        rw [← prod_erase_mul _ _ hi]
        exact h.mono (le_of_eq (by ring)))
    rw [sum_const,nsmul_eq_mul,← mul_assoc] at hu
    simpa [flux,price] using hu.scale (-1)

theorem ordered_cost (o : T → ℕ) (hc : ∀ i, Continuous (C i)) {w : T → ℝ}
    (hb : ∀ i, ∀ s ∈ Set.Icc (0:ℝ) 1, Cap (C i s) (w i)) (S : Finset T) :
    Cap (ordered o C S 0) (∏ i ∈ S, w i) := by
  simpa using ordered_cap o hc hb S _ (Set.left_mem_Icc.mpr zero_le_one)

end Polymer

end Kondo
