module

public import Kondo.ProbeGroup

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Probe

open Kondo.Flow Polymer

variable {V I : Type} [Fintype V] {A B C D S X P H' : Op V}
  {a b t d k q : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

open Growth
variable {o : V → ℕ} {J : V → V → ℝ} {η f : V → ℝ} {i j : V}
  {g u δ : ℝ} {n m : ℕ} {R U : Finset V}

variable {s : Finset I} {F : I → V × V → ℝ}

def isolated (s : Finset I) (F : I → V × V → ℝ) :=
  ∀ x, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → F i x = 0 ∨ F j x = 0

omit [Fintype V] in
theorem at_one (h : isolated s F) (w : I → Bool) (t : ℝ) (x : V × V)
    {i : I} (hi : i ∈ s) (hn : F i x ≠ 0) :
    combined F s w t x = sign (w i) * t * F i x := by
  refine sum_eq_single_of_mem i hi (fun j hj hne => ?_)
  rw [(h x i hi j hj hne.symm).resolve_left hn,mul_zero]

omit [Fintype V] in
theorem small_sum (h : isolated s F) (w : I → Bool) (ht : 0 ≤ t)
    (hk : ∀ i, ∀ x, |F i x| ≤ k) (htk : t*k ≤ 1/300) :
    Arrows.Small (combined F s w t) := by
  intro x
  by_cases he : ∃ i ∈ s, F i x ≠ 0
  · obtain ⟨i,hi,hn⟩ := he
    rw [at_one h w t x hi hn,abs_mul,abs_mul,sign_abs,one_mul,abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left (hk i x) ht).trans htk
  push Not at he
  rw [combined,sum_eq_zero (fun i hi => by rw [he i hi,mul_zero])]
  norm_num

omit [Fintype V] in
theorem sum_sq (h : isolated s F) (w : I → Bool) (t : ℝ) (x : V × V) :
    (combined F s w t x)^2 = ∑ i ∈ s, t^2*(F i x)^2 := by
  by_cases he : ∃ i ∈ s, F i x ≠ 0
  · obtain ⟨i,hi,hn⟩ := he
    rw [at_one h w t x hi hn,mul_pow,mul_pow,← sq_abs (sign _),sign_abs,one_pow,one_mul,
      sum_eq_single_of_mem i hi]
    intro j hj hne
    simp [(h x i hi j hj hne.symm).resolve_left hn]
  push Not at he
  rw [combined,sum_eq_zero (fun i hi => by rw [he i hi,mul_zero])]
  symm
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  exact sum_eq_zero fun i hi => by simp [he i hi]

theorem combined_cost (h : isolated s F) (w : I → Bool) (t : ℝ) (J : V → V → ℝ) :
    Arrows.cost J (combined F s w t) = t^2 * ∑ i ∈ s, Arrows.cost J (F i) := by
  simp only [Arrows.cost,Arrows.row,mul_pow,sum_sq h,Finset.mul_sum]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

end Probe

end Kondo
