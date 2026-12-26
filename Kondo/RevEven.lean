module

public import Kondo.RevConvolve
public import Kondo.RevWeight
public import Kondo.RevSeriesUpper

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

open DOS
variable {N : ℕ} [NeZero N]

open MeasureTheory Set Levels
variable {f h : ℝ → ℝ} {s d C B : ℝ}

def series (b : ℕ → ℝ) (v : ℕ → ℝ → ℝ) (m : ℕ) (s : ℝ) :=
  ∑ n ∈ range m, conv b n * v n s

theorem weighted_conv (b : ℕ → ℝ) (v : ℕ → ℝ) (a : ℝ)
    (h : ∀ i j, a*(w i s*w j s) = v (i+j)) (n : ℕ) :
    a * conv (fun i => b i * w i s) n = conv b n * v n := by
  rw [conv,conv,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  have hh := h i (n-i)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hh
  rw [← hh]
  ring

theorem squeeze (b : ℕ → ℝ) (v : ℕ → ℝ → ℝ) (m : ℕ) (hb : ∀ i, 0 ≤ b i)
    (ha : 0 ≤ x) (h : ∀ i j, x*(w i s*w j s) = v (i+j) s) :
    series b v m s ≤ x*(∑ i ∈ range m, b i*w i s)^2 ∧
    x*(∑ i ∈ range m, b i*w i s)^2 ≤ series b v (2*m) s := by
  obtain ⟨h1,h2⟩ := bounds (fun i => b i*w i s) (fun i => mul_nonneg (hb i) (w_pos i s).le) m
  have hl := mul_le_mul_of_nonneg_left h1 ha
  have hu := mul_le_mul_of_nonneg_left h2 ha
  rw [Finset.mul_sum] at hl hu
  simp only [weighted_conv b (fun i => v i s) x h] at hl hu
  exact ⟨hl,hu⟩

theorem even_poly (N : ℕ) [NeZero N] (m : ℕ) (s : ℝ) :
    series (mom N) raise m s ≤ s^2*poly N m s^2 ∧
    s^2*poly N m s^2 ≤ series (mom N) raise (2*m) s :=
  squeeze _ _ _ (mom_nn _) (sq_nonneg s) (fun i j => w_even i j s)

theorem series_nn {b : ℕ → ℝ} {v : ℕ → ℝ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hv : ∀ n s, 0 ≤ v n s) (m : ℕ) (s : ℝ) : 0 ≤ series b v m s :=
  sum_nonneg fun _ _ => mul_nonneg (sum_nonneg fun _ _ => mul_nonneg (hb _) (hb _)) (hv _ _)

theorem series_int (b : ℕ → ℝ) {v : ℕ → ℝ → ℝ}
    (hv : ∀ n, IntegrableOn (v n) (Ioi 0)) (m : ℕ) : IntegrableOn (series b v m) (Ioi 0) :=
  integrable_finsetSum _ fun i _ => (hv i).const_mul _

end Reverse

end Kondo
