module

public import Kondo.CoilInvert

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Axis

open Real DOS Reverse Bloch Coil
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d r t : ℝ} {u a z c w : ℂ}


def U (s r : ℝ) := 1+s^2+r^2
def gap (s r : ℝ) := √(U s r^2-4*r^2)
def top (s r : ℝ) := (U s r+gap s r)/2
def ratio (s r : ℝ) := r/top s r

theorem gap_sq (s r : ℝ) : gap s r^2 = U s r^2-4*r^2 := by
  refine Real.sq_sqrt ?_
  unfold U
  linarith only [sq_nonneg (1+s^2-r^2),sq_nonneg (r*s)]

theorem gap_lower (_hs : 0 < s) (r : ℝ) :
    2*s ≤ gap s r ∧ 2*s*r ≤ gap s r ∧ |1+s^2-r^2| ≤ gap s r := by
  have h0 : 0 ≤ gap s r := Real.sqrt_nonneg _
  have ht := gap_sq s r
  unfold U at ht
  refine ⟨?_,?_,abs_le.mpr ⟨?_,?_⟩⟩
  · nlinarith only [h0,ht,sq_nonneg (s^2+r^2-1)]
  · nlinarith only [h0,ht,sq_nonneg (1+s^2-r^2)]
  · nlinarith only [h0,ht,sq_nonneg (s*r)]
  · nlinarith only [h0,ht,sq_nonneg (s*r)]

theorem gap_pos (hs : 0 < s) (r : ℝ) : 0 < gap s r :=
  lt_of_lt_of_le (by positivity) (gap_lower hs r).1

theorem top_min (hs : 0 < s) (r : ℝ) :
    1 ≤ top s r ∧ r^2 ≤ top s r ∧ r*(1+s) ≤ top s r := by
  obtain ⟨_,ha,hb⟩ := gap_lower hs r
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  unfold top U
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [ha,hl,hu,sq_nonneg (r-1),sq_nonneg s]

theorem top_pos (hs : 0 < s) (r : ℝ) : 0 < top s r :=
  lt_of_lt_of_le zero_lt_one (top_min hs r).1

theorem top_eq (hs : 0 < s) (r : ℝ) :
    top s r-r^2/top s r = gap s r ∧ top s r+r^2/top s r = U s r := by
  have h := top_pos hs r
  constructor <;> field_simp <;> unfold top <;> linarith only [gap_sq s r]

theorem ratio_max (hs : 0 < s) (hr : 0 ≤ r) :
    0 ≤ ratio s r ∧ ratio s r ≤ 1/(1+s) := by
  have ht := top_pos hs r
  refine ⟨div_nonneg hr ht.le,?_⟩
  rw [ratio,div_le_div_iff₀ ht (by positivity),one_mul]
  exact (top_min hs r).2.2

end Axis

end Kondo
