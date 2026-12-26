module

public import Kondo.SourceSplit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {s : ℝ}

open Resp

namespace Levels

variable (L : Levels A) (w : Weights (Config V)) {a b : ℝ}

theorem bound_hub_line (ho : Function.Injective o) (j : V) (t : Bool) :
    Bound (L.cols w (fun i => atSite j locZ * oddLine o (hubForce t) i)) (1/4) := by
  let F := oddLine o (hubForce t)
  have he (i k : V) :
      anti (atSite j locZ * F i)ᵀ (atSite j locZ * F k) =
      (1/4:ℝ) • anti (F i)ᵀ (F k) := by
    have hz : (atSite j locZ)ᵀ = atSite j locZ := by rw [lift_transpose,z_trans]
    have hx : atSite j locZ * (F i)ᵀ = (F i)ᵀ * atSite j locZ := by
      have hh := congrArg Matrix.transpose (hubZ o t i j)
      rw [transpose_mul,transpose_mul,hz] at hh
      exact hh.symm
    rw [normal_pair (by rw [hz]) hx (by rw [hz]; exact hx) (by rw [hz]; exact hubZ _ _ _ _),
      hz,← lift_mul,z_square,lift_smul,lift_one,smul_mul_assoc,one_mul]
  apply L.bound_orth w (by norm_num)
  · intro i
    change L.avg w (anti (atSite j locZ * F i)ᵀ (atSite j locZ * F i)) ≤ _
    rw [he,odd_pair,hubGram,lift_smul,lift_one,map_smul,map_smul,avg_one]
    norm_num
  intro i k hi
  change anti (atSite j locZ * F i)ᵀ (atSite j locZ * F k) = _
  rw [he,show anti (F i)ᵀ (F k) = 0 from odd_anti ho (force_graded 0 1 t) hi,smul_zero]

theorem bound_k (ho : Function.Injective o) (h : Prices (L.avg w) a b) (t : Bool) :
    Bound (L.cols w (oddLine o (Kforce t))) a := by
  have hf := force_graded 1 0 t
  rw [Kforce_eq] at hf
  refine L.bound_odd w ho hf h.1 (fun i => ?_)
  rw [Kforce_gram]
  exact h.2.2.1 i t

theorem bound_zk (ho : Function.Injective o) (h : Prices (L.avg w) a b) (j : V) (t : Bool) :
    Bound (L.cols w (away o j locZ (Kforce t))) (a/2) := by
  have hf := force_graded 1 0 t
  rw [Kforce_eq] at hf
  refine L.bound_away w ho hf z_even (by rw [z_trans]) j (show 0 ≤ a/2 by linarith [h.1]) ?_
  intro i
  rw [z_trans,z_square,lift_smul,lift_one,smul_mul_assoc,one_mul,Kforce_gram,
    map_smul,smul_eq_mul]
  linarith [h.2.2.1 i t]

theorem bound_d (ho : Function.Injective o) (h : Prices (L.avg w) a b) (j : V) (t : Bool) :
    Bound (L.cols w (away o j torque (lower t))) b := by
  refine L.bound_away w ho (lower_odd t) torque_even (by simp) j h.2.1 ?_
  intro i
  rw [anti,add_comm ((lower t)ᵀ * _),local_mixed,ite_eq_left rfl,lift_one,mul_one]
  exact h.2.2.2 j

theorem bound_sk (ho : Function.Injective o) (h : Prices (L.avg w) a b) (j : V) (t : Bool)
    {k : ℝ} (hk : 0 ≤ k) (hs : (a/2)^2 + (a/2+b)^2 ≤ k^2) :
    Bound (L.cols w (spinK o j t)) k := by
  have h0 := L.bound_focus w o (Kspin t) j (show 0 ≤ a/2 by linarith [h.1]) (by
    rw [Kspin_gram,lift_smul,map_smul,smul_eq_mul]
    linarith [h.2.2.1 j t])
  have hh := (L.bound_zk w ho h j t).add (L.bound_d w ho h j t)
  apply Bound.split (fun i => i = j) h0 hh hk hs
  · intro i hi
    subst i
    ext r
    simp only [Matrix.col,Matrix.transpose_apply,cols_apply,↓reduceIte,spinK_at]
  intro i hi
  rw [← L.cols_add]
  ext r
  simp only [Matrix.col,Matrix.transpose_apply,cols_apply,away,ite_eq_right hi,spinK]
  rfl

end Levels

end Kondo
