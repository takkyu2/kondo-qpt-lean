module

public import Kondo.WallGate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {m : ℕ} {t b : Period m} {x y : Cube m} {a : Axis}

theorem flip_cut {V : Type} {J : V → V → ℝ} {η : V → ℝ} {x y : V}
    (hj : ∀ i j, J i j = J j i) (hc : CanCut J η x y) : CanCut J η y x := by
  obtain ⟨W,l,r,σ,hw,k,rfl,rfl⟩ := hc
  refine ⟨W,r,l,-σ,⟨?_,?_,?_,?_,?_,?_⟩,k,rfl,rfl⟩
  · have hh : Sum.elim r l = Sum.elim l r ∘ (Equiv.sumComm W W) := by
      funext i
      cases i <;> rfl
    rw [hh]
    exact hw.sides.comp (Equiv.sumComm W W).bijective
  · intro i
    simp [hw.sign]
  · intro i j
    rw [hw.inside,Pi.neg_apply,Pi.neg_apply,neg_mul_neg,mul_assoc,
      mul_mul_mul_comm (σ i),hw.sign,hw.sign,one_mul,mul_one]
  · intro i j hn
    rw [hj,hw.match' _ _ (Ne.symm hn)]
  · intro i
    rw [hw.color,Pi.neg_apply,neg_mul_neg,hj]
    exact hw.cut i
  intro i
  rw [hw.color,neg_neg]

theorem lower_wall (x : Cube m) (a : Axis) :
    CanCut (cubeJ m) cubeColor x (step x (a,false)) := by
  have hi : halfCube a (x a) x := by simp [halfCube,inside]
  refine ⟨_,_,_,_,wall a (x a),⟨x,hi⟩,rfl,?_⟩
  change face a (x a) x = _
  funext k
  by_cases hk : k = a
  · simp [step,delta,invert,hk,add_comm]
  rw [face_off hk,coord_off _ _ hk]

theorem cube_cuts (x y : Cube m) (h : cubeJ m x y ≠ 0) :
    CanCut (cubeJ m) cubeColor x y := by
  obtain ⟨⟨a,s⟩,rfl⟩ := (cube_shell m).cover x y h
  cases s
  · exact lower_wall x a
  have ht := flip_cut cube_symm (lower_wall (step x (a,true)) a)
  rw [show step (step x (a,true)) (a,false) = x from back x (a,true)] at ht
  exact ht

end Mirror

theorem cube_gaussian (m : ℕ) (d : ℝ) (hd : 0 < d) (f : Cube m → ℝ) :
    let K := freeK (cubeJ m) d
    minEnergy (rkky K cubeColor) ≤ minEnergy (bentSpin K cubeColor f) := by
  exact Mirror.dominate hd cube_symm (cube_bip m) cube_connected Mirror.cube_cuts f

end Kondo
