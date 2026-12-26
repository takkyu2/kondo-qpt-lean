module

public import Kondo.HoneyMixed
public import Kondo.Transfer

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pairing

open Plane

variable {L : ℕ} {g u a k ε : ℝ} {d : Axis}
  {I D V : Type} [Fintype I] [Fintype D] [Fintype V] {p : I → V} {q : D → V}

def stamp (p : I → V) (a : I → ℝ) (x : V) := ∑ i, if p i = x then a i else 0

omit [Fintype V] in
theorem stamp_at (hp : Function.Injective p) (a : I → ℝ) (i : I) :
    stamp p a (p i) = a i := by simp [stamp,hp.eq_iff]

omit [Fintype V] in
theorem stamp_mem [DecidableEq V] (p : I → V) (a : I → ℝ) {x : V} (h : stamp p a x ≠ 0) :
    x ∈ univ.image p := by
  by_contra hn
  have hh : ∀ i, p i ≠ x := fun i hi => hn (mem_image.mpr ⟨i,mem_univ _,hi⟩)
  exact h (by simp [stamp,hh])

theorem stamp_apply (hp : Function.Injective p) (a : I → ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ x, f (stamp p a x) = ∑ i, f (a i) := by
  rw [← sum_subset (subset_univ (univ.image p)) (by
    intro x _ hx
    rw [show stamp p a x = 0 by by_contra h; exact hx (stamp_mem p a h),hf]),
    sum_image hp.injOn]
  simp only [stamp_at hp]

theorem stamp_op (p : I → V) (a : I → ℝ) (X : V → Op V) :
    (∑ x, stamp p a x • X x) = ∑ i, a i • X (p i) := by
  simp only [stamp,Finset.sum_smul,ite_smul,zero_smul]
  rw [sum_comm]
  simp

def size (a : I → ℝ) (b : D → ℝ) :=
  1 + ((Fintype.card (Bool × I) : ℝ) + Fintype.card D) +
    (2 * ∑ i, |a i|) + ∑ j, |b j|

theorem size_pos (a : I → ℝ) (b : D → ℝ) : 0 < size a b := by unfold size; positivity

def bundle (p : Bool × I → V) (a : I → ℝ) := stamp p (fun z => a z.2)

theorem bundle_sum {p : Bool × I → V} (hp : Function.Injective p) (a : I → ℝ)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ x, f (bundle p a x) = 2 * ∑ i, f (a i) := by
  rw [bundle,stamp_apply hp _ f hf,Fintype.sum_prod_type,Fintype.sum_bool,two_mul]

end Pairing

end Kondo
