module

public import Kondo.CubicShift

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

abbrev Signs := Axis → Bool

def reflect (u : Signs) (x : Cube m) : Cube m := fun a => if u a then -x a else x a

@[simp] theorem reflect_zero (u : Signs) (m : ℕ) : reflect u (0 : Cube m) = 0 := by
  ext i
  simp [reflect]

@[simp] theorem twice_reflect (u : Signs) (x : Cube m) : reflect u (reflect u x) = x := by
  ext i
  unfold reflect
  split <;> simp

def axes (u : Signs) (m : ℕ) : Equiv.Perm (Cube m) :=
  ⟨reflect u,reflect u,twice_reflect u,twice_reflect u⟩

def switch (u : Signs) : Equiv.Perm (Axis × Bool) where
  toFun p := (p.1,p.2 ^^ u p.1)
  invFun p := (p.1,p.2 ^^ u p.1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem change_step (u : Signs) (x : Cube m) (p : Axis × Bool) :
    step (reflect u x) (switch u p) = reflect u (step x p) := by
  funext a
  by_cases he : a=p.1
  · subst a
    cases h : u p.1 <;> cases hb : p.2 <;> simp [reflect,step,delta,switch,h,hb] <;> abel
  simp [reflect,step,delta,switch,he]

theorem change_gauge (u : Signs) (x : Cube m) (a : Axis) :
    gauge (reflect u x) a = gauge x a := by
  unfold gauge
  refine prod_congr rfl fun i _ => ?_
  unfold reflect
  split
  · split <;> simp [stagger_neg]
  rfl

def mirror (u : Signs) (m : ℕ) : Motion (cubeJ m) :=
  signedBondMotion step (fun x p => gauge x p.1) (axes u m) (switch u)
    (fun _ => 1) (fun _ => one_mul _) (change_step u)
    (fun x p => by rw [one_mul,mul_one]; exact change_gauge _ _ _)

theorem symmetry (hd : 0 < d) (u : Signs) (x : Cube m) :
    Cubic.kernel m d (reflect u x) = Cubic.kernel m d x := by
  let M := mirror u m
  have hh := Mirror.cov_kernel M.site cube_symm cube_symm M.sq M.hop hd 0 x
  change freeK (cubeJ m) d (reflect u 0) (reflect u x) = _ at hh
  rw [reflect_zero] at hh
  exact hh

end Routes

end Kondo
