module

public import Kondo.HopBlock

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

open Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {J : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  (hw : Wall J η l r σ) (hp : bipartite J η)

def reshape := turn hw.sides (t := fun i => η (l i)*σ i) (mirror_sign hw hp)

def line (i : W) (s : Bool) := c (ordering W) i s
def exchangeEdge (X : Op W) (i : W) (s : Bool) :=
  (line i s)ᵀ * X * line i s + line i s * X * (line i s)ᵀ

def splitHop (o : V → ℕ) (i j : V) (s : Bool) := (c o i s)ᵀ * c o j s

theorem turn_first (i j : W) (s : Bool) (v : Config V → ℝ) :
    reshape hw hp ((J (l i) (l j) • splitHop (priority hw.sides) (l i) (l j) s) *ᵥ v) =
     (J (l i) (l j) • splitHop (ordering W) i j s) * reshape hw hp v := by
  rw [smul_mulVec,map_smul,smul_mul_assoc]
  exact congrArg (J (l i) (l j) • ·) (turn_ll hw.sides
    (t := fun i => η (l i)*σ i) (mirror_sign hw hp) i j s v)

theorem turn_last (i j : W) (s : Bool) (v : Config V → ℝ) :
    reshape hw hp ((J (r i) (r j) • splitHop (priority hw.sides) (r i) (r j) s) *ᵥ v) =
      reshape hw hp v * (J (l i) (l j) • splitHop (ordering W) i j s) := by
  rw [smul_mulVec,map_smul,mul_smul_comm,reshape,splitHop,turn_rr,smul_smul,hop_sign hw hp]
  by_cases he : j = i
  · subst j
    rw [no_loop hp,neg_zero,zero_smul,zero_smul]
  have hm := car_mixed (ordering W) (ordering_injective W) j i s s
  simp only [he,false_and,↓reduceIte] at hm
  rw [eq_neg_of_add_eq_zero_left hm,mul_neg,neg_smul,smul_neg,neg_neg]
  rfl

theorem turn_cross (i : W) (s : Bool) (v : Config V → ℝ) :
    reshape hw hp ((J (l i) (r i) • (splitHop (priority hw.sides) (l i) (r i) s +
      splitHop (priority hw.sides) (r i) (l i) s)) *ᵥ v) =
      (η (l i)*σ i*J (l i) (r i)) • exchangeEdge (reshape hw hp v) i s := by
  rw [reshape,smul_mulVec,add_mulVec,map_smul,map_add,splitHop,splitHop,turn_lr,turn_rl,
    ← smul_add,smul_smul,mul_comm]
  rfl

end Clifford

end Kondo
