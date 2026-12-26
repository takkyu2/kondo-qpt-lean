module

public import Kondo.CWalkWeight
public import Kondo.RevEven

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

variable {b x : ℝ}

def raised (b : ℝ) (n : ℕ) (s : ℝ) := weight b n s - weight b (n+1) s

theorem even_mul (hb : 0 < b) (s : ℝ) (i j : ℕ) :
    s^2 * (weight b i s * weight b j s) = raised b (i+j) s := by
  rw [raised,weight,weight,weight,weight,pow_succ (baseAt b s) (i+j)]
  simp only [pow_add (baseAt b s) i j]
  generalize baseAt b s ^ i = u
  generalize baseAt b s ^ j = v
  unfold baseAt
  field_simp
  ring

theorem odd_mul (hb : 0 < b) (s : ℝ) (i j : ℕ) :
    weight b i s * weight b j s = weight b (i+j+1) s / b := by
  rw [weight,weight,weight,pow_succ (baseAt b s) (i+j)]
  simp only [pow_add (baseAt b s) i j]
  generalize baseAt b s ^ i = u
  generalize baseAt b s ^ j = v
  unfold baseAt
  field_simp

theorem squeeze (f : ℕ → ℝ) (v : ℕ → ℝ → ℝ) (u : ℕ → ℝ) (l : ℕ)
    (hf : ∀ i, 0 ≤ f i) (hu : ∀ i, 0 ≤ u i) (hx : 0 ≤ x)
    (h : ∀ i j, x*(u i*u j) = v (i+j) s) :
    series f v l s ≤ x*(∑ i ∈ range l, f i*u i)^2 ∧
    x*(∑ i ∈ range l, f i*u i)^2 ≤ series f v (2*l) s := by
  have he (n : ℕ) : x * conv (fun i => f i * u i) n = conv f n * v n s := by
    rw [conv,conv,Finset.mul_sum,Finset.sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hh := h i (n-i)
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hh
    rw [← hh]
    ring
  obtain ⟨h1,h2⟩ := bounds (fun i => f i*u i) (fun i => mul_nonneg (hf i) (hu i)) l
  have hl := mul_le_mul_of_nonneg_left h1 hx
  have hh := mul_le_mul_of_nonneg_left h2 hx
  rw [Finset.mul_sum] at hl hh
  simp only [he] at hl hh
  exact ⟨hl,hh⟩

end CWalk

end Kondo
