module

public import Kondo.CubeHop
public import Kondo.FreeBound

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

def hop2 (f : Cube m → ℂ) (x : Cube m) (a b : Axis) :=
    ∑ u : Bool, ∑ v : Bool, (gauge x a:ℂ) *
      (gauge (step x (a,u)) b * f (step (step x (a,u)) (b,v)))

theorem cross (f : Cube m → ℂ) (x : Cube m) {a b : Axis} (hab : a < b) :
    hop2 f x a b = -(hop2 f x b a) := by
  rw [hop2,hop2,sum_comm,← sum_neg_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun u _ => ?_
  have hm : step (step x (a,u)) (b,v) = step (step x (b,v)) (a,u) := add_right_comm _ _ _
  simp only [gauge_step,hab,not_lt.mpr hab.le,↓reduceIte,hm,Complex.ofReal_neg]
  ring

theorem along (f : Cube m → ℂ) (x : Cube m) (a : Axis) :
    hop2 f x a a = 2*f x + f (x+delta (a,true)+delta (a,true)) +
      f (x-delta (a,true)-delta (a,true)) := by
  have hg : (gauge x a : ℂ)*gauge x a = 1 := by rw [← Complex.ofReal_mul,gauge_sq]; rfl
  have hd : (delta (a,false) : Cube m) = -delta (a,true) := by
    ext i
    by_cases hi : i = a <;> simp [delta,hi]
  simp only [hop2,Fintype.sum_bool,gauge_step,lt_self_iff_false,↓reduceIte,← mul_assoc,hg,one_mul]
  simp only [step,hd,← sub_eq_add_neg,add_sub_cancel_right,sub_add_cancel]
  ring

theorem hop_square (f : Cube m → ℂ) (x : Cube m) :
    (hopping (cubeJ m) *ᵥ (hopping (cubeJ m) *ᵥ f)) x =
      6*f x + ∑ a, (f (x+delta (a,true)+delta (a,true)) +
        f (x-delta (a,true)-delta (a,true))) := by
  have he : (hopping (cubeJ m) *ᵥ (hopping (cubeJ m) *ᵥ f)) x = ∑ a, ∑ b, hop2 f x a b := by
    simp only [cubeJ,bonds_action,Fintype.sum_prod_type,Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    rfl
  rw [he]
  simp only [Fin.sum_univ_three,along,cross f x (by decide : (0:Axis)<1),
    cross f x (by decide : (0:Axis)<2),cross f x (by decide : (1:Axis)<2)]
  ring

end Routes

end Kondo
