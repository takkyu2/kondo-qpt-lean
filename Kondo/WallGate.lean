module

public import Kondo.WallHop

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {m : ℕ} {t b : Period m} {x y : Cube m} {a : Axis}

def halfCube (a : Axis) (b : Period m) := fun x : Cube m => inside (x a-b)

theorem cross_edge (hx : halfCube a b x) (hy : ¬halfCube a b y) (he : cubeJ m x y ≠ 0) :
    y = face a b x ∧ stagger (x a - b) = 1 ∧ cubeJ m x y = gauge x a := by
  obtain ⟨d,rfl⟩ := (cube_shell m).cover x y he
  have ha : a = d.1 := by
    by_contra hn
    exact hy (by rw [halfCube,coord_off _ _ hn]; exact hx)
  have hs : step x d a-b = x a-b+(if d.2 then 1 else -1) := by
    simp [step,delta,ha]
    abel
  unfold halfCube at hx hy
  rw [hs] at hy
  obtain ⟨hr,hz⟩ := fall hx d.2 hy
  refine ⟨?_,hz,by rw [edgeSign,ha]⟩
  funext k
  by_cases hk : k = a
  · subst k
    rw [face_axis,← hr,← hs,sub_add_cancel]
  rw [face_off hk,coord_off _ _ (by rwa [← ha])]

theorem wall (a : Axis) (b : Period m) :
    Wall (cubeJ m) cubeColor (Subtype.val : Subtype (halfCube a b) → Cube m)
      (face a b ∘ Subtype.val) (seamSign a b ∘ Subtype.val) := by
  have ho (i : Subtype (halfCube a b)) : ¬halfCube a b (face a b i.val) :=
    fun hf => (face_cut _ _ _).mp hf i.property
  refine ⟨paired_of_flip _ _ (invol _ _) (face_cut _ _), fun i => seam_sq _ _ _,
    fun i j => (faceMotion a b).hop i.val j.val,?_,?_,fun i => face_color _ _ _⟩
  · intro i j hn
    by_contra hj
    exact hn (Subtype.ext ((invol a b).injective (cross_edge i.property (ho j) hj).1.symm))
  intro i
  by_cases he : cubeJ m i.val (face a b i.val) = 0
  · simp [he]
  obtain ⟨_,hs,hg⟩ := cross_edge i.property (ho i) he
  simp only [Function.comp_apply,seamSign,hs,hg,mul_one,← mul_assoc,(cube_bip m).1,
    one_mul,gauge_sq,zero_le_one]

end Mirror

end Kondo
