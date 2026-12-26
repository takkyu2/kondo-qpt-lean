module

public import Kondo.RouteAtlas
public import Kondo.CubicQpos
public import Kondo.CWalkSize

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

open Kondo.Cubic

theorem near_base (h : CWalk.Size m d) : 0.008045526 ≤ kernel m d (delta (0,true)) := by
  have ht := known100 h
  have he : address m (1,0,0) = delta (0,true) := by
    rw [address,← cast_E]
    exact congrArg (castZ m) three_unit
  rw [he] at ht
  norm_num at ht
  linarith

theorem adjacent (h : CWalk.Size m d) (a : Axis) (b : Bool) :
    0.008045526 ≤ kernel m d (delta (a,b)) := by
  have he : move (Equiv.swap 0 a) (delta (0,true) : Cube m) = delta (a,true) := by
    ext i
    obtain ⟨i,rfl⟩ := (Equiv.swap 0 a).surjective i
    rw [move_at]
    have hi : Equiv.swap 0 a i = a ↔ i=0 := by
      constructor
      · exact fun h => (Equiv.swap 0 a).injective (h.trans (Equiv.swap_apply_left _ _).symm)
      · rintro rfl
        exact Equiv.swap_apply_left _ _
    simp [delta,Pi.single_apply,hi]
  have hv := near_base h
  rw [← kernel_perm h.pos (Equiv.swap 0 a),he] at hv
  cases b
  · have hd : (delta (a,false) : Cube m) = -delta (a,true) := by
      ext i
      by_cases hi : i=a <;> simp [delta,hi]
    rw [hd,kernel_sym _ h.pos]
    exact hv
  exact hv

theorem near_lower (h : CWalk.Size m d) (i : Cube m) :
    0.008045526 * near m i ≤ kernel m d i := by
  by_cases hi : cubeJ m 0 i = 0
  · rw [near,hi,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact kernel_nonneg m h.pos _
  obtain ⟨⟨a,b⟩,rfl⟩ := (cube_shell m).cover 0 i hi
  rw [near,edgeSign,sq,gauge_sq,mul_one,step,zero_add]
  exact adjacent h a b

end Routes

end Kondo
