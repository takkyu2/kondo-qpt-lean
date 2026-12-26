module

public import Kondo.ModeDens

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

def radial (n : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, f (max i (max j k))

theorem radial_succ (n : ℕ) (f : ℕ → ℝ) :
    radial (n+1) f =
      radial n f + (3*(n:ℝ)^2 + 3*n + 1)*f n := by
  have h1 (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
      (∑ k ∈ range (n+1), f (max i (max j k))) =
        (∑ k ∈ range n, f (max i (max j k))) + f n := by
    rw [sum_range_succ,max_eq_right hj,max_eq_right hi]
  have h2 (i : ℕ) (hi : i ≤ n) :
      (∑ j ∈ range (n+1), ∑ k ∈ range (n+1), f (max i (max j k))) =
        (∑ j ∈ range n, ∑ k ∈ range n, f (max i (max j k))) +
        n*f n + ((n:ℝ)+1)*f n := by
    have ha : (∑ k ∈ range (n+1), f (max i (max n k))) = ((n:ℝ)+1)*f n := by
      refine (sum_congr rfl (g := fun _ => f n) fun k hk => ?_).trans ?_
      · rw [max_eq_left (Nat.le_of_lt_succ (mem_range.mp hk)),max_eq_right hi]
      simp
    rw [sum_range_succ,ha]
    congr 1
    refine (sum_congr rfl (fun j hj => h1 i j hi (mem_range.mp hj).le)).trans ?_
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have h3 : (∑ j ∈ range (n+1), ∑ k ∈ range (n+1), f (max n (max j k))) =
      ((n:ℝ)+1)^2*f n := by
    have he : ∀ j ∈ range (n+1), ∀ k ∈ range (n+1), max n (max j k) = n :=
      fun j hj k hk => max_eq_left (max_le (Nat.le_of_lt_succ (mem_range.mp hj))
        (Nat.le_of_lt_succ (mem_range.mp hk)))
    refine (sum_congr rfl (g := fun _ => ∑ _k ∈ range (n+1), f n) fun j hj =>
      sum_congr rfl (fun k hk => congrArg f (he j hj k hk))).trans ?_
    simp
    ring
  unfold radial
  rw [sum_range_succ,h3]
  rw [sum_congr rfl (fun i hi => h2 i (mem_range.mp hi).le)]
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  ring

theorem radial_inverse (n : ℕ) :
    radial n (fun k => 1/(2*(k:ℝ)+1)^2) ≤ n := by
  induction n with
  | zero => simp [radial]
  | succ n ih =>
    rw [radial_succ,Nat.cast_succ]
    refine add_le_add ih ?_
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

end DOS

end Kondo
