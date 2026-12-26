module

public import Kondo.FoldSide

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

open Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

variable {t : W → ℝ} (ht : ∀ i, t i*t i = 1)

theorem turn_l {A B : Atom} (ha : double * A = B * double)
    (i : W) (v : Config V → ℝ) :
    turn h ht (atSite (l i) A *ᵥ v) = atSite i B * turn h ht v := by
  have hb : phase W * atSite i A = atSite i B * phase W := by
    rw [phase,tensor_local,local_tensor,ha]
  rw [turn_eq,raw_left,← Matrix.mul_assoc,hb,turn_eq]
  simp only [Matrix.mul_assoc]

theorem turn_r {A B : Atom} (i : W) (ha : Aᵀ * particle (t i) = particle (t i) * B)
    (v : Config V → ℝ) :
    turn h ht (atSite (r i) A *ᵥ v) = turn h ht v * atSite i B := by
  have hb : (atSite i A)ᵀ * right t = right t * atSite i B := by
    rw [lift_transpose,right,tensor_local,local_tensor,ha]
  rw [turn_eq,turn_eq,raw_right]
  simp only [Matrix.mul_assoc,hb]

theorem turn_jl (i : W) (v : Config V → ℝ) :
    turn h ht (jw (priority h) (l i) *ᵥ v) =
      (allP W * jw (ordering W) i * atSite i (diagonal parity)) * turn h ht v := by
  have hp : jw (ordering W) i * phase W = phase W * jw (ordering W) i :=
    jw_tensor_even _ _ _ (fun _ => double_even)
  have hd : atSite i (diagonal parity) * phase W = phase W * atSite i (diagonal parity) :=
    tensor_comm _ double_even
  have hb : (allP W * jw (ordering W) i * atSite i (diagonal parity)) * phase W =
      phase W * (allP W * jw (ordering W) i * atSite i (diagonal parity)) := by
    rw [Matrix.mul_assoc,hd,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (phase W),hp]
    simp only [← Matrix.mul_assoc,allP_phase]
  rw [turn_eq,turn_eq,raw_jl,← Matrix.mul_assoc,← hb]
  simp only [Matrix.mul_assoc]

theorem turn_jr (i : W) (v : Config V → ℝ) :
    turn h ht (jw (priority h) (r i) *ᵥ v) =
      allP W * turn h ht v * jw (ordering W) i := by
  have hp : jw (ordering W) i * right t = right t * jw (ordering W) i :=
    jw_tensor_even _ _ _ (fun _ => particle_even _)
  rw [turn_eq,turn_eq,raw_jr,← Matrix.mul_assoc,← Matrix.mul_assoc,allP_phase]
  simp only [Matrix.mul_assoc,hp]

end Clifford

end Kondo
