module

public import Kondo.BendMin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Mirror

variable {V : Type} [Fintype V] {J K L : V → V → ℝ} {s d t : ℝ}
  {η f : V → ℝ} {A B : Matrix V V ℂ}

variable {ω : Op V →ₗ[ℝ] ℝ}

omit [Fintype V] in
theorem debit_abs {x : V → ℝ} (hf : smallField f) (hx : smallField x) (i j : V) :
    |debit f x i j| ≤ 1 := by
  have hs := hf.sq i j
  have ht := hx.sq i j
  rw [debit,abs_le]
  constructor <;> nlinarith [sq_nonneg (f i-f j-(x i-x j)),sq_nonneg (f i-f j+(x i-x j))]

theorem rkky_cost (he : ∀ i, η i * η i = 1) (hw : State ω) (K L : V → V → ℝ) :
    ω (rkky K η) - ω (rkky L η) ≤ distK K L := by
  simp only [rkky,map_sum,map_smul,smul_eq_mul,← sum_sub_distrib,distK]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [← sub_mul]
  apply le_trans (le_abs_self _)
  rw [abs_mul,pairWeight,pairWeight,← sub_div,
    show -(η j * η i * K i j) - -(η j * η i * L i j) = -(η j * η i * (K i j-L i j)) by ring,abs_div,abs_neg,abs_mul,
    abs_mul,abs_sign he,abs_sign he,one_mul,one_mul]
  norm_num
  nlinarith [(cap_pair j i).mean hw,abs_nonneg (K i j-L i j)]

theorem field_cost (he : ∀ i, η i * η i = 1) (hw : State ω) (hf : smallField f)
    (hk : ∀ i j, K i j = K j i) (hl : ∀ i j, L i j = L j i) :
    ω (bentSpin K η f) - ω (bentSpin L η f) ≤ 2*distK K L := by
  rw [debit_formula hw hk,debit_formula hw hl,add_sub_add_comm,two_mul]
  apply add_le_add (rkky_cost he hw K L)
  simp only [← sum_sub_distrib,distK]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← sub_mul]
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_of_le_one_right
    (abs_nonneg _) (debit_abs hf (small_signal he hw) i j)))

def value (J : V → V → ℝ) (η : V → ℝ) (d : ℝ) (f : V → ℝ) :=
  minEnergy (bentSpin (freeK J d) η f)

theorem value_cost (he : ∀ i, η i * η i = 1) (hf : smallField f)
    (hj : ∀ i j, J i j = J j i) (hk : ∀ i j, K i j = K j i) (d : ℝ) :
    value J η d f - value K η d f ≤ 2*distK (freeK J d) (freeK K d) := by
  obtain ⟨ω,hw,hm⟩ := minEnergy_exists (bentSpin (freeK K d) η f)
  unfold value
  rw [hm]
  exact (sub_le_sub (minEnergy_le _ hw) le_rfl).trans
    (field_cost he hw hf (DOS.kernel_symmetric hj d) (DOS.kernel_symmetric hk d))

theorem small_value (hj : ∀ i j, J i j = J j i) (hd : 0 < d)
    (he : ∀ i, η i * η i = 1) (f : V → ℝ) :
    ∃ p, smallField p ∧ value J η d p ≤ value J η d f := by
  obtain ⟨ω,hw,hm⟩ := minEnergy_exists (bentSpin (freeK J d) η f)
  refine ⟨_,small_signal he hw,?_⟩
  unfold value
  rw [hm]
  exact (minEnergy_le _ hw).trans
    (best_signal hw (DOS.kernel_symmetric hj d) (freeK_nn hj hd) η f)

end Mirror

end Kondo
