module

public import Kondo.ArrowSmooth
public import Kondo.ArrowYoung
public import Kondo.ShieldPrice

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Arrows

open Pulse Mirror Growth

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  {g u a t ε : ℝ} {f b c : V × V → ℝ}

theorem lower {n m h : ℕ} (hn : n+3 = 4*m+6+h) (hh : h ≤ 3)
    {o : Honey n → ℕ} {f : Honey n × Honey n → ℝ} (p : Mild o (honeyJ n) g u a)
    (hε : 0 < ε) (hsf : Skew f) (hf : Small f)
    (hn' : collar a ε * (96*((n:ℝ)+3)) ≤ Fintype.card (Honey n)) :
    a * minEnergy (H o (honeyJ n) g u) ≤
      debit o (honeyJ n) honeyColor g u a f + ε*Fintype.card (Honey n) := by
  let t := ε/12
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨z,hz,hp,he⟩ := smooth hn hh p ht hsf hf
  have hl := low p (honey_bip n) (fun i => (honey_sq i).le) hz hε
  have hu : (216/ε)*cost (honeyJ n) z ≤ (ε/4)*Fintype.card (Honey n) := by
    calc
      _ = ((216/ε)/t) * (t*cost (honeyJ n) z) := by field_simp
      _ ≤ ((216/ε)/t) * (3*(t+2*priceCost a)*(96*((n:ℝ)+3))) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = (ε/4)*(collar a ε * (96*((n:ℝ)+3))) := by
        simp only [collar,← mul_assoc,← div_mul_eq_mul_div]
        unfold t
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hn' (by positivity)
  unfold t at hp
  linarith only [hl,hp,hu]

end Arrows

end Kondo
