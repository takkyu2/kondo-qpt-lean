module

public import Kondo.PhaseZ

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

variable {m : ℕ}

abbrev CubeFreq (m : ℕ) := Period m × Period m × Period m

def freq (k : CubeFreq m) : Cube m := ![k.1,k.2.1,k.2.2]

def cubeWave (x : Cube m) (k : CubeFreq m) (y : Cube m) :=
  ∏ a, standing (freq k a) (x a) (y a)

theorem cubeWave_step (x : Cube m) (k : CubeFreq m) (y : Cube m) (d : Axis × Bool) :
    cubeWave x k (step y d) =
      root (freq k d.1 * if d.2 then 1 else -1) * cubeWave x k y := by
  let f (z : Cube m) (a : Axis) := standing (freq k a) (x a) (z a)
  have he (z : Cube m) : cubeWave x k z =
      f z d.1 * ∏ a ∈ univ.erase d.1, f z a := (mul_prod_erase _ _ (mem_univ _)).symm
  have hm : (∏ a ∈ univ.erase d.1, f (step y d) a) = ∏ a ∈ univ.erase d.1, f y a := by
    refine prod_congr rfl fun a ha => ?_
    simp only [f,coord_off y d (mem_erase.mp ha).1]
  rw [he,hm,he y]
  simp [f,step,delta,standing_shift,mul_assoc]

theorem sum_three {N : ℕ} [NeZero N] (x y : Axis → ZMod N) :
    (∑ i, ∑ j, ∑ k, standing i (x 0) (y 0) * standing j (x 1) (y 1) *
      standing k (x 2) (y 2)) =
      if y = x then (N:ℂ) * (N*N) else 0 := by
  have he : y = x ↔ y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2 := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl,rfl⟩
    rintro ⟨h0,h1,h2⟩
    funext a
    fin_cases a <;> assumption
  simp only [mul_assoc,← Finset.mul_sum,standing_sum,← Finset.sum_mul,he]
  by_cases h0 : y 0 = x 0 <;> by_cases h1 : y 1 = x 1 <;> by_cases h2 : y 2 = x 2 <;>
    simp [h0,h1,h2]

theorem cubeWave_sum (x y : Cube m) :
    ∑ k, cubeWave x k y = if y = x then (Fintype.card (CubeFreq m) : ℂ) else 0 := by
  simp only [CubeFreq,Fintype.sum_prod_type,cubeWave,Fin.prod_univ_three,freq,
    Fin.isValue,cons_val_zero,cons_val_one,cons_val_two,Fintype.card_prod,Period,ZMod.card,Nat.cast_mul]
  exact sum_three x y

end DOS

end Kondo
