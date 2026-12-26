module

public import Kondo.CubicNear

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Cubic

open DOS Real
open scoped ComplexConjugate

variable {m n N : ℕ} {d s x y g T : ℝ} {K : Cube m → Cube m → ℝ}
  {w f v : Cube m → ℝ}

theorem char_delta (k : Cube m) (i : Axis) (b : Bool) :
    char k (delta (i,b)) = root (k i * (if b then 1 else -1)) := by
  rw [char,prod_eq_single i]
  · simp [delta]
  · intro j _ hj
    simp [delta,hj]
  simp

theorem qaxis (k : Cube m) :
    Q k = ∑ i, 2 * (1 - (root (k i)).re) := by
  rw [Q,energy_form,near_sum (fun i => 1 - co k i),Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp [co,char_delta,two_mul]
  ring

theorem qaxis_nn (k : Period m) : 0 ≤ 2 * (1 - (root k).re) := by
  have hh : (root k).re ≤ 1 := (Complex.re_le_norm _).trans_eq (root_norm _)
  linarith

theorem Q_pos {k : Cube m} (hk : k ≠ 0) : 0 < Q k := by
  by_contra! hn
  apply hk
  funext i
  have hh : 2 * (1 - (root (k i)).re) ≤ 0 := by
    rw [qaxis] at hn
    exact (single_le_sum (f := fun j => 2 * (1 - (root (k j)).re))
      (fun j _ => qaxis_nn _) (mem_univ i)).trans hn
  have he : root (k i) = 1 := by
    have hz := Complex.sq_norm (root (k i))
    rw [root_norm,Complex.normSq_apply] at hz
    apply Complex.ext <;> simp only [Complex.one_re,Complex.one_im] <;> nlinarith
  exact ZMod.injective_stdAddChar (he.trans root_zero.symm)

end Cubic

end Kondo
