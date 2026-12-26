module

public import Kondo.CutMove
public import Kondo.LogTail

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

def signal (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) (i : V) := η i * ω (atSite i locZ)

def smallField (f : V → ℝ) : Prop := ∀ i, |f i| ≤ 1/2

omit [Fintype V] in
theorem abs_sign (h : ∀ i, η i * η i = 1) (i : V) : |η i| = 1 := by
  have : η i = 1 ∨ η i = -1 := sq_eq_one_iff.mp (by rw [pow_two,h])
  rcases this with he | he <;> simp [he]

theorem small_signal (h : ∀ i, η i * η i = 1) (hw : State ω) :
    smallField (signal η ω) := by
  intro i
  rw [signal,abs_mul,abs_sign h,one_mul]
  exact (cap_z i).mean hw

omit [Fintype V] in
theorem smallField.delta (h : smallField f) (i j : V) : |f i-f j| ≤ 1 :=
  (abs_sub _ _).trans (by linarith [h i,h j])

omit [Fintype V] in
theorem smallField.sq (h : smallField f) (i j : V) : (f i-f j)^2 ≤ 1 := by
  rw [← sq_abs]
  nlinarith [h.delta i j,abs_nonneg (f i-f j)]

def debit (f x : V → ℝ) (i j : V) :=
  ((f i-f j-(x i-x j))^2 - (x i-x j)^2)/4

theorem debit_formula (hw : State ω) (hk : ∀ i j, K i j = K j i) (η f : V → ℝ) :
    ω (bentSpin K η f) =
      ω (rkky K η) + ∑ i, ∑ j, K i j * debit f (signal η ω) i j := by
  simp only [bentSpin,map_add,map_sum,map_smul,map_sub,hw.1,smul_eq_mul,mul_one]
  congr 1
  let x := signal η ω
  let c (i j : V) := K i j*(f j-f i)*(x i - f i/2)
  change (∑ i, ∑ j, c i j) = _
  have he : (∑ i, ∑ j, c i j) = ∑ i, ∑ j, (c i j + c j i)/2 := by
    simp only [← Finset.sum_div,sum_add_distrib]
    rw [sum_comm (f := c)]
    ring
  rw [he]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    dsimp [debit,c,x]
    rw [hk j i]
    ring

theorem best_signal (hw : State ω) (hk : ∀ i j, K i j = K j i)
    (hn : ∀ i j, 0 ≤ K i j) (η f : V → ℝ) :
    ω (bentSpin K η (signal η ω)) ≤ ω (bentSpin K η f) := by
  rw [debit_formula hw hk,debit_formula hw hk]
  refine add_le_add_right (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ?_ (hn i j)) _
  unfold debit
  rw [sub_self]
  linarith only [sq_nonneg (f i-f j-(signal η ω i-signal η ω j))]

end Mirror

end Kondo
