module

public import Kondo.BasisQ

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V] {A B : Op V} {η : V → ℝ} {T : ℝ}

theorem finite_entropy {I : Type} [Fintype I] [Nonempty I] {p e : I → ℝ}
    (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hp : ∀ i, p i * Real.exp (e i) ≤ 1) :
    (∑ i, p i * e i) ≤ Real.log (Fintype.card I) := by
  have h := convexOn_exp.map_sum_le (p := e) (fun i _ => hn i) hs (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  rw [Real.le_log_iff_exp_le (by positivity)]
  exact h.trans ((sum_le_sum (fun i _ => hp i)).trans (by simp))

namespace Levels

variable (L : Levels A)

def qMass (T : ℝ) (c : Bool) (i : Config V) :=
  (Real.exp (-L.e i / T) * L.rep (selectQ V c) i i) / partitionQ A T c

theorem mass_pos (h : FiniteLaw A η) (T : ℝ) (c : Bool) (i : Config V) :
    0 ≤ L.qMass T c i :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (L.select_nonneg c i))
    ((Real.exp_pos _).le.trans (L.part_min h T c))

theorem mass_sum (h : FiniteLaw A η) (T : ℝ) (c : Bool) :
    ∑ i, L.qMass T c i = 1 := by
  simp only [qMass,← Finset.sum_div,← L.part_eq]
  exact div_self ((Real.exp_pos _).trans_le (L.part_min h T c)).ne'

theorem mass_cap (h : FiniteLaw A η) (T : ℝ) (c : Bool) (i : Config V) :
    L.qMass T c i * Real.exp ((L.e i-L.bottom)/T) ≤ 1 := by
  have hz := (Real.exp_pos _).trans_le (L.part_min h T c)
  rw [qMass,div_mul_eq_mul_div,div_le_iff₀ hz,one_mul,
    mul_right_comm,← Real.exp_add,← add_div,
    show -L.e i + (L.e i - L.bottom) = -L.bottom by ring]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (L.select_le c i)).trans
    (L.part_min h T c)

theorem gibbs_energy (hq : totalQ V * A = A * totalQ V) (T : ℝ) (c : Bool) :
    gibbs A T c A = ∑ i, L.qMass T c i * L.e i := by
  rw [L.gibbs_eq,select_comm hq,mul_assoc,select_sq,rep_mul,rep_self,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [qMass,diagonal_mul,div_mul_eq_mul_div]
  ring

end Levels

end Kondo
