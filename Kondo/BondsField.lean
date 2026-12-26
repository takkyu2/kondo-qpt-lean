module

public import Kondo.RowIndex

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Mirror

variable {m n h : ℕ} {r : Period m} {x y : Panel m n}

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ}

def rowEnergy (J : V → V → ℝ) (f : V → ℝ) (x : V) := ∑ j, (J x j * (f x-f j))^2

theorem row_nn (J : V → V → ℝ) (f : V → ℝ) (x : V) : 0 ≤ rowEnergy J f x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem row_le {f : V → ℝ} (hf : smallField f) (x : V) :
    rowEnergy J f x ≤ ∑ j, (J x j)^2 := by
  unfold rowEnergy
  refine sum_le_sum fun j _ => ?_
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (hf.sq _ _)

theorem bond_row (f : V → D → V) (w : V → D → ℝ) (x : V)
    (hf : Function.Injective (f x)) (p : V → ℝ) :
    rowEnergy (bonds f w) p x = ∑ d, (w x d * (p x-p (f x d)))^2 := by
  have he (j : V) : (bonds f w x j * (p x-p j))^2 =
      ∑ a, if f x a = j then (w x a * (p x-p (f x a)))^2 else 0 := by
    by_cases h : ∃ a, f x a = j
    · obtain ⟨a,rfl⟩ := h
      simp [bonds_at f w x hf,hf.eq_iff]
    push Not at h
    simp [bonds,h]
  simp only [rowEnergy,he]
  rw [sum_comm]
  simp

theorem honey_row_bound (p : Honey n → ℝ) (hp : smallField p) (x : Honey n) :
    rowEnergy (honeyJ n) p x ≤ 3 := (row_le hp x).trans_eq (honey_sq x)

theorem honey_row (p : Honey n → ℝ) (x : Honey n) :
    rowEnergy (honeyJ n) p x = ∑ a, (p x-p (honeyStep x a))^2 := by
  simpa [honeyJ] using bond_row honeyStep (fun _ _ => 1) x (honey_inj x) p

def sideRow (a : Axis) (p : Honey n → ℝ) (x : Honey n) :=
  ∑ d : Axis, if d = a then 0 else (p x-p (honeyStep x d))^2

theorem side_nonneg (a : Axis) (p : Honey n → ℝ) (x : Honey n) : 0 ≤ sideRow a p x :=
  sum_nonneg fun _ _ => by split <;> positivity

theorem side_balance (p : Honey n → ℝ) :
    ∃ a : Axis, 3*(∑ x, sideRow a p x) ≤ 2*edges (honeyJ n) p := by
  have he (x : Honey n) :
      (∑ a, sideRow a p x) = 2*rowEnergy (honeyJ n) p x := by
    rw [honey_row]
    simp [sideRow,Fin.sum_univ_three]
    ring
  obtain ⟨a,_,ha⟩ := exists_min_image (univ : Finset Axis) (fun a => ∑ x, sideRow a p x)
    univ_nonempty
  use a
  have hh := sum_le_sum ha
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hh
  simp only [he,← Finset.mul_sum,Fintype.card_fin,Nat.cast_ofNat] at hh
  exact hh

end Mirror

end Kondo
