module

public import Kondo.PolarCopy
public import Kondo.SpinMirror
public import Kondo.GreenBlock

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

variable {J K : V → V → ℝ} {F G H' : V → Op V} {A B : W → Op W}
  {u v w : Config V → ℝ}

def score (K : V → V → ℝ) (F : V → Op V) : Op V :=
  ∑ i, ∑ j, K i j • ((F i)ᵀ * F j)

structure RefKernel (l r : W → V) (K : V → V → ℝ) : Prop where
  sym : ∀ i j, K i j = K j i
  same : ∀ i j, K (r i) (r j) = K (l i) (l j)
  pos : (Matrix.of fun i j => K (l i) (r j)).PosSemidef

def Mapped (F : V → Op V) (A B : W → Op W) :=
  ∀ v i, mirrorMap h (F (l i) *ᵥ v) = A i * mirrorMap h v ∧
    mirrorMap h (F (r i) *ᵥ v) = mirrorMap h v * B i

theorem score_form (K : V → V → ℝ) (F : V → Op V) (v : Config V → ℝ) :
    v ⬝ᵥ score K F *ᵥ v = ∑ i, ∑ j, K i j * ((F i *ᵥ v) ⬝ᵥ (F j *ᵥ v)) := by
  simp only [score,sum_mulVec,dotProduct_sum,smul_mulVec,dotProduct_smul,smul_eq_mul,
    ← mulVec_mulVec]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun i _ => by
    rw [dotProduct_mulVec,vecMul_transpose]

include h in
theorem split_sum (f : V → ℝ) :
    ∑ i, f i = (∑ i, f (l i)) + ∑ i, f (r i) := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ h) f,Fintype.sum_sum_type]
  rfl

include h in
theorem split_score (hk : RefKernel l r K) (F : V → Op V) (v : Config V → ℝ) :
    v ⬝ᵥ score K F *ᵥ v =
      (∑ i, ∑ j, K (l i) (l j) * ((F (l i) *ᵥ v) ⬝ᵥ (F (l j) *ᵥ v))) +
      (∑ i, ∑ j, K (l i) (l j) * ((F (r i) *ᵥ v) ⬝ᵥ (F (r j) *ᵥ v))) +
      2*(∑ i, ∑ j, K (l i) (r j) * ((F (l i) *ᵥ v) ⬝ᵥ (F (r j) *ᵥ v))) := by
  have hr : (∑ i, ∑ j, K (r i) (l j) * ((F (r i) *ᵥ v) ⬝ᵥ (F (l j) *ᵥ v))) =
      ∑ i, ∑ j, K (l i) (r j) * ((F (l i) *ᵥ v) ⬝ᵥ (F (r j) *ᵥ v)) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun i _ => by
      rw [hk.sym (r i),dotProduct_comm]
  rw [score_form,split_sum h]
  simp_rw [show ∀ x, (∑ j, K x j * ((F x *ᵥ v) ⬝ᵥ (F j *ᵥ v))) = _ from
    fun x => split_sum h (fun j => K x j * ((F x *ᵥ v) ⬝ᵥ (F j *ᵥ v)))]
  simp only [sum_add_distrib,hk.same,hr]
  ring

end Mirror

end Kondo
