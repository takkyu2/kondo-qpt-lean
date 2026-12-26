module

public import Kondo.QuartOrder
public import Kondo.TableMotion

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype V] {π : X → V} {τ : X → ℝ}
  {o : V → ℕ} {J : V → V → ℝ} {T : ℝ} {z : List X} {W : List (Field X)} {x : X}
  {E : Levels (oneBody J)} {L : X → X → ℝ}
variable {G : X → Dir → ℝ} {φ : X → ℝ} {U : V → Mono} {u : ℝ}

open Growth

def occ (i : V) (s : Bool) := atSite i ((lower s)ᵀ * lower s)

theorem double_occ (i : V) :
    occ i true + occ i false - (2:ℝ) • (occ i false * occ i true) = 1 - Q i := by
  have he : (lower true)ᵀ * lower true + (lower false)ᵀ * lower false -
      (2:ℝ) • (((lower false)ᵀ * lower false) * ((lower true)ᵀ * lower true)) =
      1 - charge*charge := by
    rw [charge_square,identity8]
    simp +decide [lower,mul_add,add_mul,mul_sub,sub_mul,transpose_add,transpose_sub,E_mul]
    module
  simpa only [lift_add,lift_sub,lift_smul,lift_mul,lift_one,occ,Q] using
    congrArg (atSite i) he

theorem folded (ho : Function.Injective o) (i : V) :
    (c o i false)ᵀ * ((c o i true)ᵀ * (c o i true * c o i false)) =
      occ i false * occ i true := by
  have h₁ := car_mixed o ho i i false true
  rw [ite_eq_right (by simp)] at h₁
  have h₂ := car o ho i i false true
  rw [occ,occ,← lift_pair o,← lift_pair o,mul_assoc,← mul_assoc (c o i false),
    eq_neg_of_add_eq_zero_left h₁,neg_mul,mul_assoc,eq_neg_of_add_eq_zero_left h₂]
  simp only [mul_neg,neg_neg]

variable (o : V → ℕ) (J : V → V → ℝ) (π : X → V) (τ : X → ℝ) (x : X)

theorem eval_count (s : Bool) :
    evalWord o J π τ (countPair x s) = Slab.motion (kinetic o J) (occ (π x) s) (τ x) := by
  simp only [evalWord,Wick.product,countPair,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,stamp,Wick.timed,Wick.orient,Bool.false_eq_true,↓reduceIte]
  rw [occ,← lift_pair o,motion_mul]

theorem eval_four (ho : Function.Injective o) :
    evalWord o J π τ (quartet x) =
      Slab.motion (kinetic o J) (occ (π x) false * occ (π x) true) (τ x) := by
  simp only [evalWord,Wick.product,quartet,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,stamp,Wick.timed,Wick.orient,Bool.false_eq_true,↓reduceIte]
  rw [← folded ho,motion_mul,motion_mul,motion_mul]

end Gas.Hub

end Kondo
