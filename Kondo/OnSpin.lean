module

public import Kondo.Freeze

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

namespace Fold

variable {v w : Config V → ℝ} {i j : V} {s t p q : Bits V}

def ActsSpin (o : V → ℕ) (η : V → ℝ) (A : Op V) : Prop :=
  ∀ (s p q : Bits V) (v w x : Config V → ℝ),
    wave o η x = freeze s p q (wave o η v) (wave o η w) →
    wave o η (A *ᵥ x) = freeze s p q (wave o η v) (wave o η (A *ᵥ w))

namespace ActsSpin

theorem mul (ha : ActsSpin o η A) (hb : ActsSpin o η B) : ActsSpin o η (A*B) := by
  intro s p q v w x h
  rw [← mulVec_mulVec,← mulVec_mulVec]
  exact ha s p q v _ _ (hb s p q v w x h)

theorem add (ha : ActsSpin o η A) (hb : ActsSpin o η B) : ActsSpin o η (A+B) := by
  intro s p q v w x h
  rw [add_mulVec,add_mulVec,map_add,map_add,ha s p q v w x h,hb s p q v w x h]
  funext t
  simp only [Pi.add_apply,freeze,Matrix.add_apply,add_smul]

theorem scale (ha : ActsSpin o η A) (r : ℝ) : ActsSpin o η (r • A) := by
  intro s p q v w x h
  rw [smul_mulVec,smul_mulVec,map_smul,map_smul,ha s p q v w x h]
  funext t
  simp only [Pi.smul_apply,freeze,Matrix.smul_apply,smul_eq_mul,smul_smul]

theorem sum {D : Type} [Fintype D] {F : D → Op V} (h : ∀ i, ActsSpin o η (F i)) :
    ActsSpin o η (∑ i, F i) := by
  intro s p q v w x hx
  rw [Matrix.sum_mulVec,Matrix.sum_mulVec,map_sum,map_sum]
  simp_rw [fun i => h i s p q v w x hx]
  funext t
  simp only [Finset.sum_apply,freeze,Matrix.sum_apply,sum_smul]

theorem local_z (o : V → ℕ) (η : V → ℝ) (i : V) :
    ActsSpin o η (atSite i locZ) := by
  intro s p q v w x h
  ext t a b
  rw [wave_z,h]
  simp only [freeze,Matrix.smul_apply,smul_eq_mul,wave_z]
  ring

theorem up (o : V → ℕ) (hp : ∀ i, η i * η i = 1) (i : V) :
    ActsSpin o η (atSite i raiseS) := by
  intro s p q v w x h
  funext t
  rw [wave_raise hp,h]
  simp only [freeze,wave_raise hp]
  split <;> simp [smul_smul]

theorem down (o : V → ℕ) (hp : ∀ i, η i * η i = 1) (i : V) :
    ActsSpin o η (atSite i raiseSᵀ) := by
  intro s p q v w x h
  funext t
  rw [wave_lower hp,h]
  simp only [freeze,wave_lower hp]
  split <;> simp [smul_smul]

theorem bond (o : V → ℕ) (hp : ∀ i, η i * η i = 1) (i j : V) :
    ActsSpin o η (spinPair i j) :=
  ((local_z o η i).mul (local_z o η j)).add
    ((((up o hp i).mul (down o hp j)).add ((down o hp i).mul (up o hp j))).scale _)

theorem on_rkky (o : V → ℕ) (hp : ∀ i, η i * η i = 1) (K : V → V → ℝ) :
    ActsSpin o η (rkky K η) :=
  sum fun i => sum fun j => (bond o hp i j).scale _

end ActsSpin

end Fold

end Kondo
