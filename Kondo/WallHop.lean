module

public import Kondo.CubePlane

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {m : ℕ} {t b : Period m} {x y : Cube m} {a : Axis}

def seamSign (a : Axis) (b : Period m) (x : Cube m) :=
  cubeColor x * gauge x a * stagger (x a-b)

theorem seam_sq (a : Axis) (b : Period m) (x : Cube m) :
    seamSign a b x * seamSign a b x = 1 := by
  unfold seamSign
  rw [mul_mul_mul_comm,phase2,mul_one,mul_mul_mul_comm,(cube_bip m).1,gauge_sq,one_mul]

def flipDir (a : Axis) : Equiv.Perm (Axis × Bool) where
  toFun d := (d.1,if a = d.1 then !d.2 else d.2)
  invFun d := (d.1,if a = d.1 then !d.2 else d.2)
  left_inv := by intro d; by_cases h : a = d.1 <;> simp [h]
  right_inv := by intro d; by_cases h : a = d.1 <;> simp [h]

theorem mirror_step (a : Axis) (b : Period m) (x : Cube m) (d : Axis × Bool) :
    step (face a b x) (flipDir a d) = face a b (step x d) := by
  funext k
  by_cases he : k = a
  · subst k
    cases h : d.2 <;> by_cases hd : a = d.1 <;>
      simp [step,delta,flipDir,invert,hd,h] <;> abel
  rw [face_off he]
  simp only [step,Pi.add_apply,face_off he]
  by_cases hd : a = d.1
  · simp [delta,flipDir,hd,show k ≠ d.1 from hd ▸ he]
  simp [delta,flipDir,hd]

theorem seam_step (a : Axis) (b : Period m) (x : Cube m) (d : Axis × Bool) :
    seamSign a b x * seamSign a b (step x d) = if a < d.1 then -1 else 1 := by
  have ht := seam_sq a b x
  rcases lt_trichotomy a d.1 with h|h|h
  · simp only [seamSign,cube_bipartite,gauge_step,ite_eq_right (not_lt.mpr h.le),
      coord_off x d h.ne,neg_mul,mul_neg,ite_eq_left h]
    exact congrArg Neg.neg ht
  · have hv : stagger (step x d a-b) = -stagger (x a-b) := by
      rw [sub_eq_add_neg,sub_eq_add_neg,stagger_add,stagger_add,h,coord_flip,neg_mul]
    rw [h] at hv ht
    simp only [seamSign,cube_bipartite,gauge_step,hv,h,lt_self_iff_false,ite_false,
      neg_mul,mul_neg,neg_neg]
    exact ht
  · simp only [seamSign,cube_bipartite,gauge_step,ite_eq_left h,ite_eq_right (not_lt.mpr h.le),
      coord_off x d h.ne',neg_mul_neg]
    exact ht

def faceMotion (a : Axis) (b : Period m) : Motion (cubeJ m) :=
  signedBondMotion step (fun y d => gauge y d.1) (invol a b).toPerm (flipDir a)
    (seamSign a b) (seam_sq a b) (mirror_step a b) (by
      intro i d
      change gauge (face a b i) d.1 = _
      rw [face_gauge,seam_step]
      split <;> simp)

end Mirror

end Kondo
