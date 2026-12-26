module

public import Kondo.BasisQ

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V] {A B : Op V} {η : V → ℝ} {T : ℝ}

namespace Levels

variable (L : Levels A)
include L

theorem gibbs_state (h : FiniteLaw A η) (T : ℝ) (c : Bool) :
    State (gibbs A T c) := by
  have hz := (Real.exp_pos _).trans_le (L.part_min h T c)
  constructor
  · rw [L.gibbs_eq,mul_one,select_sq,← L.part_eq,div_self hz.ne']
  constructor
  · intro X
    have he : selectQ V c * Xᵀ * selectQ V c = (selectQ V c * X * selectQ V c)ᵀ := by
      rw [transpose_mul,transpose_mul,select_t,mul_assoc]
    rw [L.gibbs_eq,L.gibbs_eq,he,rep_trans]
    simp only [transpose_apply]
  intro X
  have he : selectQ V c * (Xᵀ * X) * selectQ V c = (X * selectQ V c)ᵀ * (X * selectQ V c) := by
    simp only [transpose_mul,select_t,mul_assoc]
  rw [L.gibbs_eq,he]
  refine div_nonneg (sum_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le ?_)) hz.le
  rw [sample]
  exact (L.sample_state i).2.2 _

theorem gibbs_half (h : FiniteLaw A η) (T : ℝ) : Half (gibbs A T true) := by
  refine ⟨L.gibbs_state h _ _,?_⟩
  rw [L.gibbs_eq,← mul_assoc,select_zero,zero_mul,zero_mul,map_zero]
  simp

theorem grand_eq (ht : 0 < T) : gibbs A T false = L.equilibrium T := by
  let z := Real.exp (L.bottom/T)
  have he (i : Config V) : L.raw T i = z * Real.exp (-L.e i/T) := by
    rw [raw,ite_eq_right ht.ne']
    unfold z
    rw [← Real.exp_add,← add_div,sub_eq_add_neg]
  have hp : (∑ j, L.raw T j) = z * partitionQ A T false := by
    rw [L.part_eq,Finset.mul_sum]
    simp only [he,selectQ,Bool.false_eq_true,↓reduceIte,rep_one,Matrix.one_apply_eq,mul_one]
  apply LinearMap.ext
  intro X
  rw [L.gibbs_eq,equilibrium,avg_eq,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  simp only [eqm,hp,selectQ,Bool.false_eq_true,↓reduceIte,one_mul,mul_one]
  rw [he,mul_div_mul_left _ _ (show z ≠ 0 from (Real.exp_pos _).ne'),div_mul_eq_mul_div]

end Levels

end Kondo
