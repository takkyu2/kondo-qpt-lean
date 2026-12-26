module

public import Kondo.TimeOrder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Pulse Kondo.Flow MeasureTheory

variable {T : Type} [DecidableEq T] {o : T → ℕ} {S R : Finset T} {i : T}
variable {V : Type} [Fintype V] {C D : T → ℝ → Op V} {X : Op V}

/-- Move an external homogeneous operator through an ordered product. -/
theorem ordered_grade (o : T → ℕ) (hc : ∀ i, Continuous (C i)) {r : ℝ}
    (S : Finset T) (he : ∀ i ∈ S, ∀ s, C i s * X = r • (X * C i s)) (s : ℝ) :
    ordered o C S s * X = (r^S.card) • (X * ordered o C S s) := by
  induction S using Finset.strongInductionOn generalizing s with
  | _ S ih =>
    by_cases hz : S = ∅
    · simp [hz]
    have hl (x : ℝ) := (ordered_deriv hc o S x).mul_const X
    have hr (x : ℝ) := ((ordered_deriv hc o S x).const_mul X).const_smul (r^S.card)
    refine congrFun (end_unique hl hr ?_ ?_) s
    · intro x
      simp only [flux,neg_mul,mul_neg,smul_neg,neg_inj,Finset.sum_mul,Finset.mul_sum,
        Finset.smul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hh := ih _ (erase_ssubset hi) (fun j hj => he j (mem_erase.mp hj).2) x
      rw [smul_mul_assoc,mul_assoc,hh,mul_smul_comm,← mul_assoc,he i hi,smul_mul_assoc,
        mul_assoc,mul_smul_comm,← card_erase_add_one hi,pow_succ]
      simp only [smul_smul]
      congr 1
      ring
    · simp [hz]

theorem ordered_reverse (o : T → ℕ) (hc : ∀ i, Continuous (C i)) {r : ℝ}
    (S : Finset T) (he : ∀ i ∈ S, ∀ s, X * C i s = r • (C i s * X)) (s : ℝ) :
    X * ordered o C S s = (r^S.card) • (ordered o C S s * X) := by
  induction S using Finset.strongInductionOn generalizing s with
  | _ S ih =>
    by_cases hz : S = ∅
    · simp [hz]
    have hl (x : ℝ) := (ordered_deriv hc o S x).const_mul X
    have hr (x : ℝ) := ((ordered_deriv hc o S x).mul_const X).const_smul (r^S.card)
    refine congrFun (end_unique hl hr ?_ ?_) s
    · intro x
      simp only [flux,neg_mul,mul_neg,smul_neg,neg_inj,Finset.sum_mul,Finset.mul_sum,
        Finset.smul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hh := ih _ (erase_ssubset hi) (fun j hj => he j (mem_erase.mp hj).2) x
      rw [mul_smul_comm,← mul_assoc,he i hi,smul_mul_assoc,mul_assoc,hh,mul_smul_comm,
        smul_mul_assoc,mul_assoc,← card_erase_add_one hi,pow_succ]
      simp only [smul_smul]
      congr 1
      ring
    · simp [hz]

end Polymer

end Kondo
