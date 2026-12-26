module

public import Kondo.L2
public import Kondo.ExactF

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp

namespace Levels

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
  (L : Levels A) {V : Type} (w : Weights I)

/-- Real spectral response for two real matrices. -/
def chi (X Y : Matrix I I ℝ) (s : ℝ) :=
  ∑ t, L.amp w X t * L.amp w Y t * poleReal (L.freq t) s

theorem chi_eq (X Y : V → Matrix I I ℝ) (s : ℝ) (i j : V) :
    L.chi w (X i) (Y j) s = (((L.cols w X)ᴴ * L.R s * L.cols w Y) i j).re := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply sum_congr rfl
  intro t _
  simp only [R,Matrix.mul_diagonal,conjTranspose_apply,cols_apply,Complex.star_def,
    Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    mul_zero,sub_zero,poleReal]
  ring

theorem chi_integrable {d : ℝ} (hd : 0 < d) (X Y : Matrix I I ℝ) :
    IntegrableOn (L.chi w X Y) (Set.Ioi d) :=
  integrable_finsetSum _ (fun t _ => (pole_integrable (L.freq t) hd).const_mul _)

theorem chi_integral {d : ℝ} (hd : 0 < d) (X Y : Matrix I I ℝ) :
    (∫ s in Set.Ioi d, L.chi w X Y s) =
      ∑ t, L.amp w X t * L.amp w Y t * ∫ s in Set.Ioi d, poleReal (L.freq t) s := by
  unfold chi
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  intro t _
  exact (pole_integrable _ hd).const_mul _

def tails (d : ℝ) (f : ℝ → ℝ) :=
  (((2:ℕ):ℝ)*(∫ s in Set.Ioi d, f s) - ∫ s in Set.Ioi (((2:ℕ):ℝ)*d), f s) / Real.pi

theorem chi_cut {d : ℝ} (hd : 0 < d) (X Y : Matrix I I ℝ) :
    L.avg w (anti Xᵀ Y) / 2 + tails d (L.chi w X Y) =
      ∑ t, L.amp w X t * L.amp w Y t * cutF d (L.freq t) := by
  rw [← L.amp_anti,tails,Nat.cast_ofNat,L.chi_integral w hd,L.chi_integral w (show 0 < 2*d by positivity)]
  simp only [Finset.mul_sum,Finset.sum_div,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [cutF,Nat.cast_ofNat]; ring

omit [Fintype I] [DecidableEq I] in
theorem pole_sq (s x : ℝ) : ‖(poleDen s x)⁻¹‖^2 = (s^2+x^2)⁻¹ := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_inv,Complex.normSq_apply,poleDen]
  simp [sq,add_comm]

theorem R_len (s : ℝ) (X : V → Matrix I I ℝ) (i : V) (t : I × I) :
    ‖(L.R s * L.cols w X) t i‖ =
      ‖(poleDen s (L.freq t))⁻¹‖ * |L.amp w (X i) t| := by
  rw [R,Matrix.diagonal_mul,cols_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]

end Levels

end Kondo
