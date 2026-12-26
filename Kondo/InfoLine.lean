module

public import Kondo.ThermoDual

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Info

open Thermo

variable {V : Type} [Fintype V] {I : Type} [Fintype I] [DecidableEq I]
  {A B X Y : Op V} {U R C D : Matrix I I ℝ} {p q d α β m : I → ℝ} {w : I → I → ℝ}
  {a b u v t T : ℝ}

def line (p q s : ℝ) := p + s*(q-p)
def slope (p q s : ℝ) := (q-p)/line p q s

theorem line_eq (p q t : ℝ) : line p q t = (1-t)*p+t*q := by unfold line; ring

theorem line_pos (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < line a b t := by
  rcases ht.1.eq_or_lt with h|h
  · simp [← h,line,ha]
  rw [line_eq]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos h hb)

theorem line_deriv (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Set.Icc (0:ℝ) 1) (u : ℝ) :
    HasDerivAt (fun s => u*Real.log (line a b s)) (u*slope a b t) t := by
  have hh := ((hasDerivAt_id' t).mul_const (b-a)).const_add a
  rw [one_mul] at hh
  exact (hh.log (line_pos ha hb ht).ne').const_mul _

theorem slope_eq (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Set.Icc (0:ℝ) 1) (u : ℝ) :
    t*(u*slope a b t) = u-u*a/line a b t := by
  have hx := (line_pos ha hb ht).ne'
  unfold slope
  field_simp
  unfold line
  ring

theorem maximizer (ha : 0 < a) (hv : u^2 = v) :
    2*u*(u/a) - a*(u/a)^2 = v/a := by
  rw [← hv]
  field_simp
  ring

end Info

end Kondo
