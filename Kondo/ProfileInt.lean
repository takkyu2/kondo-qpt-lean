module

public import Kondo.GapFunc

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

open Real

variable {d x : ℝ}

theorem prof_deriv {n : ℝ} (hn : 0 < n) (hs : 0 < s) (v : ℝ) :
    HasDerivAt (fun u : ℝ => 0.095*n * arsinh ((3*u/n)/(0.399*s)))
      (profile s (3*v/n)) v := by
  have hh := (((((hasDerivAt_id' v).const_mul 3).div_const n).div_const
    (0.399*s)).arsinh.const_mul (0.095*n))
  convert hh using 1
  have h1 : 0 < 0.399*s := by positivity
  rw [profile]
  have he : √(1 + (3*v/n/(0.399*s))^2) =
      √((3*v/n)^2+(0.399*s)^2)/(0.399*s) := by
    rw [show 1 + (3*v/n/(0.399*s))^2 = ((3*v/n)^2+(0.399*s)^2)/(0.399*s)^2 by
        field_simp; ring, Real.sqrt_div (by positivity),Real.sqrt_sq h1.le]
  rw [he,smul_eq_mul]
  have he' : 0 < √((3*v/n)^2+(0.399*s)^2) := by positivity
  generalize √((3*v/n)^2+(0.399*s)^2) = X at he' ⊢
  field_simp
  ring

theorem profile_sum {n : ℝ} (hn : 0 < n) (hs : 0 < s) (M : ℕ) :
    (∑ k ∈ range (M+1), profile s (3*(k:ℝ)/n)) ≤
      1/s + 0.095*n * arsinh ((3*M/n)/(0.399*s)) := by
  let f : ℝ → ℝ := fun t => profile s (3*t/n)
  have h : AntitoneOn f (Set.Icc 0 (0+(M:ℝ))) := by
    intro i hi j _ hij
    exact profile_mono hs (by have := hi.1; positivity) (by gcongr)
  have ht := h.sum_le_integral
  have hc : Continuous f := by
    unfold f profile
    fun_prop (disch := intro; positivity)
  simp only [zero_add] at ht
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := (M:ℝ)) (f' := f)
    (fun v _ => prof_deriv hn hs v) (hc.intervalIntegrable _ _)
  rw [he] at ht
  simp only [mul_zero,zero_div,arsinh_zero,sub_zero] at ht
  rw [sum_range_succ',add_comm]
  simp only [Nat.cast_zero,mul_zero,zero_div]
  exact add_le_add (profile_zero hs) ht

end DOS

end Kondo
