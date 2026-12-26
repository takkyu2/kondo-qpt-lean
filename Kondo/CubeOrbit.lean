module

public import Kondo.GaugeMove

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {m : ℕ}

def refocus (x : Cube m) (s : Bool) : Equiv.Perm (Cube m) where
  toFun y := if s then x-y else y-x
  invFun y := if s then x-y else y+x
  left_inv := by cases s <;> intro y <;> simp
  right_inv := by cases s <;> intro y <;> simp

def steerDir (σ : Equiv.Perm Axis) (s : Bool) : Equiv.Perm (Axis × Bool) where
  toFun d := (σ d.1,d.2 ^^ s)
  invFun d := (σ.symm d.1,d.2 ^^ s)
  left_inv := by intro d; simp
  right_inv := by intro d; simp

theorem steer_cube (x : Cube m) (s : Bool) (σ : Equiv.Perm Axis) (y : Cube m) (d : Axis × Bool) :
    step (move σ (refocus x s y)) (steerDir σ s d) = move σ (refocus x s (step y d)) := by
  funext a
  obtain ⟨a,rfl⟩ := σ.surjective a
  rw [step,Pi.add_apply,move_at,move_at]
  by_cases h : a = d.1 <;> cases s <;> cases ht : d.2 <;>
    simp [step,delta,refocus,steerDir,ht,h,σ.injective.eq_iff] <;> abel

theorem steer_gauge (x : Cube m) (s : Bool) (σ : Equiv.Perm Axis) (y : Cube m) (a : Axis) :
    gauge (move σ (refocus x s y)) (σ a) =
      gauge (move σ x) (σ a) * gauge (move σ y) (σ a) := by
  cases s
  · change gauge (move σ y - move σ x) _ = _
    rw [sub_eq_add_neg,gauge_shift,gauge_neg,mul_comm]
  · change gauge (move σ x - move σ y) _ = _
    rw [sub_eq_add_neg,gauge_shift,gauge_neg]

def anchorSign (x : Cube m) (σ : Equiv.Perm Axis) (a : Axis) := gauge (move σ x) (σ a)
theorem anchor_sq (x : Cube m) (σ : Equiv.Perm Axis) (a : Axis) :
    anchorSign x σ a * anchorSign x σ a = 1 := gauge_sq _ _

def cubeMotion (x : Cube m) (s : Bool) (σ : Equiv.Perm Axis) : Motion (cubeJ m) :=
  signedBondMotion step (fun y d => gauge y d.1) ((refocus x s).trans (move σ))
    (steerDir σ s) (coordSign σ (anchorSign x σ)) (coordSign_sq σ (anchor_sq _ _))
    (steer_cube x s σ) (by
      intro y d
      change gauge (move σ (refocus x s y)) (σ d.1) = _
      rw [steer_gauge,coordSign_step σ (anchor_sq x σ)]
      unfold anchorSign
      linear_combination -gauge (move σ x) (σ d.1) * gauge (move σ y) (σ d.1) * gauge_sq y d.1)

theorem cube_shell (m : ℕ) : Shell (cubeJ m) step := by
  refine ⟨cube_symm,cube_zero,cube_inj,?_,bonds_cover _ _,?_⟩
  · intro i a
    rw [edgeSign, ← Real.sqrt_sq_eq_abs,sq,gauge_sq,Real.sqrt_one]
  apply transitive_at (0:Cube m) (0,false)
  intro i a
  let σ := Equiv.swap 0 a.1
  have hk : move σ (refocus i a.2 i) = 0 := by simp [refocus]
  have hs : steerDir σ a.2 a = (0,false) := by simp [steerDir,σ]
  refine ⟨cubeMotion i a.2 σ,hk,?_⟩
  change move σ (refocus i a.2 (step i a)) = _
  rw [← steer_cube, hk, hs]

end Kondo
