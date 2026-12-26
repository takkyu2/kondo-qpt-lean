module

public import Kondo.S3Half

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

open MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator

namespace Slab

variable {r : ℝ} {X : Op V}

theorem leg_chart (L : Levels A) (o : V → ℕ) (a : ℝ) (x : V) (s : Bool) (i j : Config V) :
    HasSum (fun n : ℕ => coeff L i j (a^n • leg A o x s n))
      (coeff L i j (halfLine A (c o x s) a)) := by
  rw [half_chart]
  refine ((mean_exp _).mul_right _).congr_fun ?_
  intro n
  change L.rep _ i j = _
  rw [leg,map_smul,map_smul,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    nest_chart,normFactor,div_pow,mul_pow]
  field_simp

theorem rep_inj (L : Levels A) : Function.Injective L.rep := by
  have hh (X : Op V) : L.U * L.rep X * L.Uᵀ = X := by
    rw [L.rep_eq,← mul_assoc,← mul_assoc,L.right,one_mul,mul_assoc,L.right,mul_one]
  intro X Y he
  rw [← hh X,← hh Y,he]

theorem leg_sum (L : Levels A) (h : LocalCost o A r) (ho : Function.Injective o)
    (hr : |a| * r < 1) (x : V) (s : Bool) :
    HasSum (fun n : ℕ => a^n • leg A o x s n) (halfLine A (c o x s) a) := by
  have hm : Summable (fun n : ℕ => a^n • leg A o x s n) := by
    refine Cap.summable (x := fun n => (|a| * r)^n) ?_
      (summable_geometric_of_lt_one (mul_nonneg (abs_nonneg _) h.1) hr)
    intro n
    refine ((cap_leg h ho x s n).scale _).mono ?_
    rw [abs_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left
      (div_le_self (pow_nonneg h.1 _) (by simp : (1:ℝ) ≤ n+1)) (by positivity)
  convert hm.hasSum using 1
  apply rep_inj L
  ext i j
  exact (leg_chart L o a x s i j).unique (hm.hasSum.map (coeff L i j) (coeff L i j).continuous)

end Slab

end Kondo
