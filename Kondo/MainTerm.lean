module

public import Kondo.TailOrder
public import Kondo.Strength

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {g u d s : ℝ} {A : Op V}

def mainTerm (J : V → V → ℝ) (η f : V → ℝ) (i : V) (s : ℝ) :=
  ∑ y, (-(η i * η y) * f y) * ‖freeR J s y i‖^2

def leading (J : V → V → ℝ) (η f : V → ℝ) (d : ℝ) (i : V) :=
  ∑ y, η i * η y * freeK J d y i * f y

def patchCol (r : V → ℝ) (j : V) : Matrix V V ℂ :=
  Matrix.of fun x y => if y = j then (r x : ℂ) else 0

def kernelNorm (J : V → V → ℝ) (d : ℝ) (i : V) := ∑ y, freeK J d y i

theorem tails_qSq (hj : ∀ i j, J i j = J j i) (hd : 0 < d) (i : V) :
    tails d (qSq J i) = 2 * kernelNorm J d i := by
  unfold qSq
  rw [tails_sum hd (fun y s => ‖freeR J s y i‖^2) (fun y => tail_integrable hj hd _ _),
    kernelNorm,Finset.mul_sum]
  exact sum_congr rfl fun y _ => by
    unfold tails freeK freeTail
    norm_num
    ring

theorem main_int (hj : ∀ i j, J i j = J j i) (hd : 0 < d) (η f : V → ℝ) (i : V) :
    IntegrableOn (mainTerm J η f i) (Set.Ioi d) :=
  integrable_finsetSum _ (fun y _ => (tail_integrable hj hd y i).const_mul _)

theorem tails_main (hj : ∀ i j, J i j = J j i) (hd : 0 < d) (η f : V → ℝ) (i : V) :
    tails d (mainTerm J η f i) = -(2 * leading J η f d i) := by
  let F (y : V) (s : ℝ) := (-(η i * η y) * f y) * ‖freeR J s y i‖^2
  change tails d (fun s => ∑ y, F y s) = _
  rw [tails_sum hd F (fun y => (tail_integrable hj hd y i).const_mul _),leading,
    Finset.mul_sum,← sum_neg_distrib]
  exact sum_congr rfl fun y _ => by
    unfold F tails freeK freeTail
    rw [integral_const_mul,integral_const_mul]
    norm_num
    ring

theorem main_matrix (hj : ∀ i j, J i j = J j i) (hb : bipartite J η)
    (hs : 0 < s) (f : V → ℝ) (i : V) :
    (freeR J s * diagonal (fun i => (f i : ℂ)) * freeR J s) i i =
      (mainTerm J η f i s : ℂ) := by
  rw [Matrix.mul_apply,mainTerm,Complex.ofReal_sum]
  apply sum_congr rfl
  intro y _
  rw [Matrix.mul_diagonal,mul_right_comm, mul_comm (freeR J s i y),
    bubble_sign hj hb hs y i]
  push_cast
  ring

theorem patch_apply (M : Matrix V V ℂ) (r : V → ℝ) (i j : V) :
    (M * patchCol r j * M) i i = (∑ x, M i x * (r x:ℂ)) * M j i := by
  rw [Matrix.mul_apply,sum_eq_single j]
  · simp [Matrix.mul_apply,patchCol]
  · intro y _ hy
    simp [Matrix.mul_apply,patchCol,hy]
  simp

theorem patch_bound (hj : ∀ i j, J i j = J j i) (r : V → ℝ) (i j : V) (s : ℝ) :
    ‖(freeR J s * patchCol r j * freeR J s) i i‖ ≤
      len (fun x => (r x : ℂ)) * qSq J i s := by
  have hf (x : V) : freeR J s i x = freeR J s x i := by
    exact congrArg (fun M : Matrix V V ℂ => M x i) (free_trans hj s)
  have hh : ‖∑ x, freeR J s i x * (r x:ℂ)‖ ≤
      len (fun x => (r x:ℂ)) * len ((freeR J s).col i) := by
    apply (norm_sum_le _ _).trans
    simp only [norm_mul,hf]
    rw [mul_comm]
    exact cauchy ((freeR J s).col i) (fun x => (r x:ℂ))
  have hn : ‖freeR J s j i‖ ≤ len ((freeR J s).col i) := by
    apply le_of_sq_le_sq _ (len_pos _)
    rw [len_sq]
    exact single_le_sum (f := fun x => ‖freeR J s x i‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)
  rw [patch_apply,norm_mul,qSq_len,sq,← mul_assoc]
  exact mul_le_mul hh hn (norm_nonneg _) (mul_nonneg (len_pos _) (len_pos _))

end Kondo
