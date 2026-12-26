module

public import Kondo.ModeTest

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {I : Type} [Fintype I] {A B : Matrix I I ℝ} {a b : ℝ}

/-- Real Euclidean operator bound used also for the localized-spin interaction. -/
def Cap (A : Matrix I I ℝ) (a : ℝ) :=
  0 ≤ a ∧ ∀ x, size (A *ᵥ x) ≤ a * size x

namespace Cap

theorem mono (ha : Cap A a) (hab : a ≤ b) : Cap A b :=
  ⟨ha.1.trans hab,fun x =>
    (ha.2 x).trans (mul_le_mul_of_nonneg_right hab (nonneg _))⟩

theorem add (ha : Cap A a) (hb : Cap B b) : Cap (A+B) (a+b) := by
  refine ⟨add_nonneg ha.1 hb.1,fun x => ?_⟩
  rw [add_mulVec,add_mul]
  exact (size_add _ _).trans (add_le_add (ha.2 x) (hb.2 x))

theorem mul (ha : Cap A a) (hb : Cap B b) : Cap (A*B) (a*b) := by
  refine ⟨mul_nonneg ha.1 hb.1,fun x => ?_⟩
  rw [← Matrix.mulVec_mulVec,mul_assoc]
  exact (ha.2 _).trans (mul_le_mul_of_nonneg_left (hb.2 _) ha.1)

theorem scale (ha : Cap A a) (t : ℝ) : Cap (t • A) (|t| * a) := by
  refine ⟨mul_nonneg (abs_nonneg _) ha.1,fun x => ?_⟩
  rw [smul_mulVec,mul_assoc]
  have h : size (t • (A *ᵥ x)) = |t| * size (A *ᵥ x) := by
    apply (sq_eq_sq₀ (nonneg _) (mul_nonneg (abs_nonneg _) (nonneg _))).mp
    simp [size_sq,mul_pow,Finset.mul_sum]
  rw [h]
  exact mul_le_mul_of_nonneg_left (ha.2 _) (abs_nonneg _)

theorem sub (ha : Cap A a) (hb : Cap B b) : Cap (A-B) (a+b) := by
  simpa [sub_eq_add_neg] using ha.add (hb.scale (-1))

theorem commutator (ha : Cap A a) (hb : Cap B b) : Cap (comm A B) (2*a*b) := by
  rw [show 2*a*b = a*b+b*a by ring]
  exact (ha.mul hb).sub (hb.mul ha)

theorem zero : Cap (0 : Matrix I I ℝ) 0 := by
  constructor
  · exact le_rfl
  intro x
  simp [size]

theorem sum {D : Type} (S : Finset D) {X : D → Matrix I I ℝ} {k : D → ℝ}
    (hx : ∀ i ∈ S, Cap (X i) (k i)) : Cap (∑ i ∈ S, X i) (∑ i ∈ S, k i) := by
  induction S using Finset.induction_on with
  | empty => simpa using (zero (I := I))
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (hx i (mem_insert_self _ _)).add (ih fun j hj => hx j (mem_insert_of_mem hj))

theorem gram (A : Matrix I I ℝ) (x : I → ℝ) :
    size (A *ᵥ x)^2 = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
  rw [← dot_sq,← mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
    dotProduct_comm]

theorem car [DecidableEq I] (h : A*Aᵀ + Aᵀ*A = 1) : Cap A 1 := by
  refine ⟨zero_le_one,fun x => ?_⟩
  rw [one_mul]
  apply le_of_sq_le_sq _ (nonneg _)
  have hh : size (Aᵀ *ᵥ x)^2 + size (A *ᵥ x)^2 = size x^2 := by
    rw [gram,gram,transpose_transpose,← dotProduct_add,← add_mulVec,h,one_mulVec,dot_sq]
  linarith [sq_nonneg (size (Aᵀ *ᵥ x))]

end Cap

end Kondo
