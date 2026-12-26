module

public import Kondo.TimeGrade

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

theorem ordered_union (ho : Function.Injective o) (hc : ∀ i, Continuous (C i))
    (S R : Finset T) (h : Disjoint S R)
    (ha : ∀ i ∈ S, ∀ j ∈ R, ∀ x y, C i x * C j y = -(C j y * C i x)) (s : ℝ) :
    ordered o C (S ∪ R) s = cross o S R • (ordered o C S s * ordered o C R s) := by
  induction S using Finset.strongInductionOn generalizing R s with
  | _ S left =>
    induction R using Finset.strongInductionOn generalizing s with
    | _ R right =>
      have hh (x : ℝ) := ((ordered_deriv hc o S x).mul
        (ordered_deriv hc o R x)).const_smul (cross o S R)
      refine congrFun (end_unique (ordered_deriv hc o _ ) hh ?_ ?_) s
      · intro x
        simp only [neg_mul,mul_neg,← neg_add,smul_neg,neg_inj,flux,
          sum_union h,Finset.sum_mul,Finset.mul_sum,smul_add,Finset.smul_sum]
        congr 1
        · refine sum_congr rfl fun i hi => ?_
          have he := left _ (erase_ssubset hi) R (h.mono_left (erase_subset _ _))
            (fun j hj => ha j (mem_erase.mp hj).2) x
          rw [erase_union_distrib,erase_eq_of_notMem (disjoint_left.mp h hi),he,
            mul_smul_comm,smul_smul,smul_mul_assoc,smul_smul,cross_left h hi,mul_assoc]
        · refine sum_congr rfl fun i hi => ?_
          have he := right _ (erase_ssubset hi) (h.mono_right (erase_subset _ _))
            (fun j hj k hk => ha j hj k (mem_erase.mp hk).2) x
          have hg := ordered_grade (X := C i x) (r := -1) o hc S
            (fun j hj y => by rw [ha j hj i hi,neg_one_smul]) x
          rw [erase_union_distrib,erase_eq_of_notMem (disjoint_right.mp h hi),he,
            mul_smul_comm,smul_smul,mul_smul_comm,smul_smul,← mul_assoc (ordered o C S x),hg,smul_mul_assoc,
            smul_smul,mul_assoc (C i x)]
          rw [← cross_right ho h hi,mul_assoc _ ((-1:ℝ)^S.card),← mul_pow,
            show (-1:ℝ)*(-1)=1 by norm_num,one_pow,mul_one]
      · by_cases hs : S = ∅
        · simp [hs,cross]
        · simp [hs]

end Polymer

end Kondo
