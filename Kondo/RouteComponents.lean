module

public import Kondo.RouteSource
public import Kondo.RouteProject
public import Kondo.RouteEdge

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

def imag : ℂ →ₗ[ℝ] ℝ := -Complex.imLm
def real : ℂ →ₗ[ℝ] ℝ := Complex.reLm

theorem imag_le (w : ℂ) : |imag w| ≤ ‖w‖ := by
  change |-w.im| ≤ _
  rw [abs_neg]
  exact Complex.abs_im_le_norm w

theorem real_le (w : ℂ) : |real w| ≤ ‖w‖ := Complex.abs_re_le_norm _

theorem imag_eq (hs : 0 < s) {z : Z} (hz : Inside m z) :
    (s^2+(6+0))*amp s 0 imag m z = s * W 0 0 z + stepOp 0 (amp s 0 imag m) z := by
  rw [amp_step _ _ hs,init,start]
  congr 1
  by_cases he : z = 0
  · have ht := (loc_eq hz).mpr he
    rw [ht,he]
    simp [imag,parity_zero]
  have ht := mt (loc_eq hz).mp he
  simp [imag,ht,he]

theorem real_eq (hs : 0 < s) {z : Z} (hz : Inside m z) (a : Axis) :
    (s^2+(6+1))*amp s (E a) real m z =
      X 0 a z + stepOp 1 (amp s (E a) real m) z := by
  rw [amp_step _ _ hs]
  congr 1
  have ht : ∀ u : ℝ, real ((u:ℂ)-Complex.I * s *
      (if loc m (E a) z = 0 then 1 else 0)) = u := by intro u; split <;> simp [real]
  rw [ht,source hz,X,init,init]
  unfold start
  have ha : z = 0 → parity z = 1 := fun h => h ▸ parity_zero
  have hb : z+E a = 0 → parity z = -1 := by
    intro h
    have he := (parity_step z a).1
    rw [h,parity_zero] at he
    linarith
  split <;> split <;> grind

end Routes

end Kondo
