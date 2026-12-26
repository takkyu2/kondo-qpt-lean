module

public import Kondo.CubicRows
public import Kondo.ColdPowers

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Cubic

open DOS Real
open scoped ComplexConjugate

variable {m n N : ℕ} {d s x y g T : ℝ} {K : Cube m → Cube m → ℝ}
  {w f v : Cube m → ℝ}

def Prob (w : Cube m → ℝ) : Prop := Sym w ∧ (∀ i, 0 ≤ w i) ∧ total w = 1

theorem Prob.stable (hw : Prob w) : Cold.Stable basis (hat w) := by
  intro i
  simp only [hw.1.recover,abs_of_nonneg (hw.2.1 _)]
  exact (Equiv.sum_comp (Equiv.subRight i) w).trans_le hw.2.2.le

theorem Prob.bound (hw : Prob w) (k : Cube m) : |hat w k| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hw.2.2.le)
  intro i _
  rw [abs_mul,abs_of_nonneg (hw.2.1 _)]
  exact mul_le_of_le_one_right (hw.2.1 i) (co_abs _ _)

theorem zero_stable (m : ℕ) : Cold.Stable (@basis m) fun k => if k = 0 then 1 else 0 := by
  intro i
  have hv : 0 < (Fintype.card (Cube m) : ℝ) := volume m
  have hh (a b : Cube m) : basis (0 : Cube m) a * basis 0 b =
      1 / (Fintype.card (Cube m) : ℝ) := by
    rw [split_basis]
    simp [co,si,char_symm (0 : Cube m)]
  simp only [Interpolate.coeff,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,
    ↓reduceIte,hh,abs_of_pos (by positivity : 0 < 1/(Fintype.card (Cube m):ℝ)),
    sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_self hv.ne',le_refl]

theorem prob_of_row (hw : Sym w) (hn : ∀ i, 0 ≤ w i)
    (ht : 0 < total w) : Prob (fun i => w i / total w) := by
  refine ⟨fun i => congrArg (· / total w) (hw i),fun i => div_nonneg (hn i) ht.le,?_⟩
  exact (Finset.sum_div ..).symm.trans (div_self ht.ne')

end Cubic

end Kondo
