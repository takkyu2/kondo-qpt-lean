module

public import Kondo.Flux

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V]

/-- One-body h = −J in hopping units. The free resolvent is (is−h)⁻¹. -/
def freeA (J : V → V → ℝ) (s : ℝ) : Matrix V V ℂ :=
  (Complex.I * s) • (1 : Matrix V V ℂ) + Matrix.of (fun i j => (J i j : ℂ))
def freeR (J : V → V → ℝ) (s : ℝ) : Matrix V V ℂ := (freeA J s)⁻¹
def bipartite (J : V → V → ℝ) (η : V → ℝ) : Prop :=
  (∀ i, η i * η i = 1) ∧ ∀ i j, J i j ≠ 0 → η i = -η j

def hopping (J : V → V → ℝ) : Matrix V V ℂ := Matrix.of fun i j => (J i j : ℂ)
def colorD (η : V → ℝ) : Matrix V V ℂ := diagonal fun i => (η i : ℂ)

variable {J : V → V → ℝ} {η : V → ℝ} {s : ℝ}

omit [Fintype V] in
theorem hopping_adj (h : ∀ i j, J i j = J j i) : (hopping J)ᴴ = hopping J := by
  ext i j
  simp [hopping, h j i]

theorem free_trans (h : ∀ i j, J i j = J j i) (s : ℝ) : (freeR J s)ᵀ = freeR J s := by
  have ht : (freeA J s)ᵀ = freeA J s := by
    ext i j
    simp [freeA, h j i, Matrix.one_apply, eq_comm]
  rw [freeR, transpose_nonsing_inv, ht]

omit [Fintype V] in
theorem freeA_adj (h : ∀ i j, J i j = J j i) (s : ℝ) :
    (freeA J s)ᴴ = (-(Complex.I * s)) • (1 : Matrix V V ℂ) + hopping J := by
  change (_ + hopping J)ᴴ = _
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, hopping_adj h]
  simp

theorem norm_freeA (h : ∀ i j, J i j = J j i) (s : ℝ) :
    (freeA J s)ᴴ * freeA J s =
      ((s^2 : ℝ) : ℂ) • (1 : Matrix V V ℂ) + (hopping J)ᴴ * hopping J := by
  rw [freeA_adj h, hopping_adj h]
  change _ * ((Complex.I * s) • (1 : Matrix V V ℂ) + hopping J) = _
  rw [add_mul, mul_add, mul_add, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one, smul_smul]
  rw [show -(Complex.I * (s : ℂ)) * (Complex.I * s) = ((s^2 : ℝ) : ℂ) by
    push_cast
    linear_combination -(s:ℂ)^2 * Complex.I_mul_I]
  rw [neg_smul]
  abel

theorem free_unit (h : ∀ i j, J i j = J j i) (hs : 0 < s) :
    IsUnit (freeA J s).det := by
  have hd : (((s^2 : ℝ) : ℂ) • (1 : Matrix V V ℂ)).PosDef := by
    rw [← diagonal_one, ← diagonal_smul]
    apply PosDef.diagonal
    intro i
    simp [hs]
  have he : ((freeA J s)ᴴ * freeA J s).PosDef := by
    rw [norm_freeA h]
    exact hd.add_posSemidef (posSemidef_conjTranspose_mul_self _)
  have hu := (isUnit_iff_isUnit_det _).mp he.isUnit
  rw [det_mul, isUnit_iff_ne_zero] at hu
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hu)

theorem free_right (h : ∀ i j, J i j = J j i) (hs : 0 < s) :
    freeA J s * freeR J s = 1 := mul_nonsing_inv _ (free_unit h hs)

theorem free_left (h : ∀ i j, J i j = J j i) (hs : 0 < s) :
    freeR J s * freeA J s = 1 := nonsing_inv_mul _ (free_unit h hs)

theorem color_sq (h : ∀ i : V, η i * η i = 1) : colorD η * colorD η = 1 := by
  unfold colorD
  rw [diagonal_mul_diagonal]
  simp only [← Complex.ofReal_mul, h, Complex.ofReal_one, diagonal_one]

theorem hopping_anti (hb : bipartite J η) :
    colorD η * hopping J = -(hopping J * colorD η) := by
  ext i j
  simp only [colorD, hopping, diagonal_mul, mul_diagonal, of_apply, Matrix.neg_apply]
  by_cases h : J i j = 0
  · simp [h]
  · rw [hb.2 i j h]
    push_cast
    ring

theorem freeA_anti (h : ∀ i j, J i j = J j i) (hb : bipartite J η) (s : ℝ) :
    colorD η * (freeA J s)ᴴ = -(freeA J s * colorD η) := by
  rw [freeA_adj h, mul_add, mul_smul_comm, mul_one, hopping_anti hb]
  change _ = -(((Complex.I * s) • (1 : Matrix V V ℂ) + hopping J) * colorD η)
  rw [add_mul, smul_mul_assoc, one_mul, neg_smul, neg_add]

theorem freeR_adj (h : ∀ i j, J i j = J j i) (hb : bipartite J η) (hs : 0 < s) :
    (freeR J s)ᴴ = -(colorD η * freeR J s * colorD η) := by
  rw [freeR, conjTranspose_nonsing_inv]
  apply inv_eq_left_inv
  change -(colorD η * freeR J s * colorD η) * _ = _
  rw [neg_mul, mul_assoc, freeA_anti h hb, mul_neg, neg_neg, ← mul_assoc,
    mul_assoc _ (freeR J s), free_left h hs, mul_one, color_sq hb.1]

/-- The signed bubble before integration. The absolute value cannot be inserted
at the outset since its coefficient is the quantity to prove. -/
theorem bubble_sign (h : ∀ i j, J i j = J j i) (hb : bipartite J η) (hs : 0 < s) (i j : V) :
    freeR J s i j * freeR J s j i = -((η i * η j : ℝ) : ℂ) * (‖freeR J s i j‖^2 : ℝ) := by
  have he := congrArg (fun B : Matrix V V ℂ => B j i) (freeR_adj h hb hs)
  simp only [conjTranspose_apply, Complex.star_def, Matrix.neg_apply,
    colorD, mul_diagonal, diagonal_mul] at he
  have hu : ((η i : ℂ) * (η i : ℂ)) = 1 := by rw [← Complex.ofReal_mul, hb.1]; simp
  have hv : ((η j : ℂ) * (η j : ℂ)) = 1 := by rw [← Complex.ofReal_mul, hb.1]; simp
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, he, Complex.ofReal_mul]
  linear_combination
    -freeR J s i j * freeR J s j i * (η j : ℂ)^2 * hu - freeR J s i j * freeR J s j i * hv

end Kondo
