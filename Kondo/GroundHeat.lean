module

public import Kondo.GroundScalar
public import Kondo.EdgePower

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

def anchor (A : Op V) (a e : ℝ) := Real.exp (-a*e) • slabHeat A (-a)

theorem anchor_rep (L : Levels A) (a e : ℝ) :
    L.rep (anchor A a e) = diagonal (fun j => Real.exp (a*(L.e j - e))) := by
  rw [anchor,map_smul,rep_exp,← Matrix.diagonal_smul]
  congr 1
  funext i
  rw [Pi.smul_apply,smul_eq_mul,← Real.exp_add]
  congr 1;ring

theorem anchor_sq (hA : Aᵀ = A) (a e : ℝ) :
    let D := slabHeat A (-(a/2))
    anchor A a e = Real.exp (-a*e) • (Dᵀ*D) := by
  dsimp only
  rw [slabHeat_t hA,anchor,slabHeat,slabHeat,
    ← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _),
    ← add_smul,show -(-(a/2)) + -(-(a/2)) = -(-a) by ring]

def changeBasis (L : Levels A) (X : Op V) := L.U * X * L.Uᵀ

theorem entry_change (L : Levels A) (X : Op V) : L.rep (changeBasis L X) = X := by
  simp only [changeBasis,L.rep_eq,mul_assoc,L.left,mul_one]
  rw [← mul_assoc,L.left,one_mul]

end Pulse

end Kondo
