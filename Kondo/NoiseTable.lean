module

public import Kondo.NoiseFiber
public import Kondo.NoiseSubtract

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick Gas Real

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {n : ℕ} {dt T : ℝ}

theorem forward (hd : 0 < dt) (ht : 0 < T) (E : Levels (oneBody J))
    (x y : Gas.Field (Slot V n)) (ho : order x ≤ order y) :
    front E T dt x ⬝ᵥ rear E T dt y =
      kernel (freeGrid Prod.snd (clock dt) E T) x y := by
  obtain ⟨o,⟨i,x⟩,s⟩ := x
  obtain ⟨p,⟨j,y⟩,t⟩ := y
  simp only [order] at ho
  have h₁ : j.val ≤ i.val := by split_ifs at ho <;> omega
  have h₂ : ¬ (i.val:ℝ)*dt < j.val*dt :=
    not_lt_of_ge (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) hd.le)
  unfold front rear
  rw [fiber_dot]
  cases o <;> cases p
  · simp [kernel,pairing]
  · have h₃ : (j.val:ℝ)*dt < i.val*dt :=
      mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by simp at ho; omega)) hd
    by_cases he : s=t
    · subst t
      simp only [kernel,pairing,diagonalSpin,freeGrid,clock,shift,Bool.not_true,
        h₃,↓reduceIte,Bool.false_eq_true]
      exact sum_congr rfl fun k _ => by rw [orbit hd.le ht _ h₁];ring
    simp [kernel,pairing,diagonalSpin,he]
  · by_cases he : s=t
    · subst t
      simp only [kernel,pairing,diagonalSpin,freeGrid,clock,shift,Bool.not_false,
        h₂,↓reduceIte,Bool.false_eq_true,
        ← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [orbit hd.le ht _ h₁,neg_neg,show ((j.val:ℝ)*dt-i.val*dt)*(-E.e k) =
        (i.val*dt-j.val*dt)*E.e k by ring]
      ring
    simp [kernel,pairing,diagonalSpin,he,Ne.symm he]
  simp [kernel,pairing]

def table (E : Levels (oneBody J)) (ht : 0 < T) (hn : 0 < n) :
    Tri (Index V n) (kernel (onGrid E T n)) order 1 where
  left := front E T (rowStep T n)
  right := rear E T (rowStep T n)
  pos := zero_le_one
  eq := forward (step_pos ht hn) ht E
  rows _ := fiber_bound E _ _ _ (fun _ => left_size (step_pos ht hn).le (step_exact T hn) _ _)
  cols _ := fiber_bound E _ _ _ (fun _ => right_size (step_pos ht hn).le T _ _)

theorem on_grid (E : Levels (oneBody J)) (ht : 0 < T) (hn : 0 < n) :
    Gaussian (kernel (onGrid E T n)) 2 :=
  (show (1:ℝ)+1 = 2 by norm_num) ▸ (table E ht hn).gaussian (pairing_skew _)

end Noise

end Kondo
