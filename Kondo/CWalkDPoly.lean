module

public import Kondo.CWalkPole
public import Kondo.CWalkRaise
public import Kondo.CWalkConv

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CWalk

open DOS Real Reverse MeasureTheory Set
open scoped ComplexConjugate

variable {m n l i j r N : ℕ} {s d g : ℝ}

theorem diag_poly (hs : 0 < s) (hl : l ≤ m) :
    series μ evenWeight l s ≤ pole (0 : Cube m) s ∧
    pole (0 : Cube m) s ≤ series μ evenWeight (2*l) s + 2*μ l/s^2 := by
  rw [pole,onsite_eq _ hs]
  obtain ⟨h1,h2⟩ := even_squeeze l s
  obtain ⟨h3,h4⟩ := bracket hs hl
  refine ⟨h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (partial_pos _ _) h3 _)
    (sq_nonneg _)),?_⟩
  rw [mul_div_assoc]
  exact (sq_gap (partial_pos _ _) h3 (sq_nonneg s) (support m hs) h4).trans (add_le_add_left h2 _)

theorem diag_int (l : ℕ) : IntegrableOn (series μ evenWeight l) (Ioi 0) :=
  series_int _ (fun _ => raised_int (by norm_num : (0:ℝ) < 6) _) _

theorem diag_integral (l : ℕ) :
    (∫ s in Ioi 0, series μ evenWeight l s) = π/(4*√6)*diagValue l := by
  have hp : (0:ℝ) < 6 := by norm_num
  simp only [series,evenWeight,integral_finsetSum _ (fun i _ => (raised_int hp (2*i)).const_mul
    (conv μ i)),integral_const_mul,raised_integral hp,diagValue,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  ring

end CWalk

end Kondo
