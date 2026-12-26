module

public import Kondo.ShieldSmooth
public import Kondo.ShieldYoung

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

open Mirror
variable {η f b c : V → ℝ} {t ε : ℝ}

def collar (a ε : ℝ) :=
  let t := ε/12
  ((216/ε)/t) * (3*(t+2*priceCost a)) / (ε/4)

theorem collar_pos (a : ℝ) (hε : 0 < ε) : 0 < collar a ε := by
  unfold collar priceCost
  dsimp only
  positivity

theorem price_small {m h : ℕ} (hn : n+3 = 4*m+6+h) (hh : h ≤ 3)
    {o : Honey n → ℕ} {f : Honey n → ℝ} (p : Mild o (honeyJ n) g u a)
    (hε : 0 < ε) (hf : calm f)
    (hn' : collar a ε * (96*((n:ℝ)+3)) ≤ Fintype.card (Honey n)) :
    a * minEnergy (H o (honeyJ n) g u) ≤
      price o (honeyJ n) honeyColor g u a f + ε*Fintype.card (Honey n) := by
  let t := ε/12
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨z,hz,hp,he⟩ := smooth hn hh p ht hf
  have hl := price_low p (honey_bip n) (fun i => (honey_sq i).le) hz hε
  have hu : (216/ε)*edges (honeyJ n) z ≤ (ε/4)*Fintype.card (Honey n) := by
    calc
      _ = ((216/ε)/t) * (t*edges (honeyJ n) z) := by field_simp
      _ ≤ ((216/ε)/t) * (3*(t+2*priceCost a)*(96*((n:ℝ)+3))) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = (ε/4)*(collar a ε * (96*((n:ℝ)+3))) := by
        simp only [collar,← mul_assoc,← div_mul_eq_mul_div]
        unfold t
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hn' (by positivity)
  unfold t at hp
  linarith only [hl,hp,hu]

theorem collar_bound (a ε : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, 3 ≤ n ∧
      collar a ε * (96*((n:ℝ)+3)) ≤ Fintype.card (Honey n) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (48*collar a ε)
  refine ⟨N+3,?_⟩
  intro n hn
  refine ⟨by omega,?_⟩
  simp only [Honey,Fintype.card_prod,Fintype.card_bool,ZMod.card,Nat.cast_mul,Nat.cast_add,
    Nat.cast_ofNat]
  have hu : 48*collar a ε ≤ (n:ℝ)+3 := by
    have hl : (N:ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (n:ℝ)+3)]

end Growth

end Kondo
