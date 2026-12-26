module

public import Kondo.RoughData

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

/-- A resolution at x for the square of the hopping. Frequencies
with r = 0 are allowed, including finite boxes through a Dirac point. -/
structure Modes (J : V → V → ℝ) (x : V) (r : D → ℝ) (w : D → V → ℂ) : Prop where
  nonneg : ∀ k, 0 ≤ r k
  unit : ∀ k, w k x = 1
  sum : ∀ y, (∑ k, w k y) = if y = x then Fintype.card D else 0
  eigen : ∀ k, hopping J *ᵥ (hopping J *ᵥ w k) = ((r k:ℂ)^2) • w k

theorem bonds_action (next : V → D → V) (v : V → D → ℝ) (f : V → ℂ) (i : V) :
    (hopping (bonds next v) *ᵥ f) i = ∑ d, (v i d : ℂ) * f (next i d) := by
  simp only [mulVec,dotProduct,hopping,of_apply,bonds,Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_eq_single (next i d)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem normal_square (hj : ∀ i j, J i j = J j i) (s : ℝ) :
    freeA J s * (freeA J s)ᴴ = ((s:ℂ)^2) • (1 : Matrix V V ℂ) + hopping J * hopping J := by
  rw [freeA_adj hj]
  change ((Complex.I * s) • (1 : Matrix V V ℂ) + hopping J) * _ = _
  simp only [add_mul,mul_add,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,
    smul_add,smul_smul,mul_neg,neg_smul]
  rw [show Complex.I*s*(Complex.I*s) = -(s:ℂ)^2 by
    rw [← sq,mul_pow,Complex.I_sq]; ring, neg_smul]
  abel

theorem square_inv (hj : ∀ i j, J i j = J j i) (hs : 0 < s) :
    ((freeR J s)ᴴ * freeR J s) * (freeA J s * (freeA J s)ᴴ) = 1 := by
  rw [← mul_assoc,mul_assoc _ (freeR J s),free_left hj hs,mul_one,
    ← conjTranspose_mul,free_right hj hs,conjTranspose_one]

theorem inv_mode (hj : ∀ i j, J i j = J j i) (hs : 0 < s)
    {v : V → ℂ} (he : hopping J *ᵥ (hopping J *ᵥ v) = ((r:ℂ)^2) • v) :
    ((freeR J s)ᴴ * freeR J s) *ᵥ v = (((s^2+r^2)⁻¹:ℝ):ℂ) • v := by
  let B := (freeR J s)ᴴ * freeR J s
  have hh : ((↑(s^2+r^2):ℂ)) • (B *ᵥ v) = v := by
    have hv := congrArg (fun M : Matrix V V ℂ => M *ᵥ v) (square_inv hj hs)
    rw [normal_square hj,← mulVec_mulVec,add_mulVec,smul_mulVec,one_mulVec,
      ← mulVec_mulVec v,he,← add_smul,Matrix.mulVec_smul] at hv
    push_cast
    exact hv
  have hn : (↑(s^2+r^2):ℂ) ≠ 0 := by exact_mod_cast (by positivity : (s^2+r^2:ℝ) ≠ 0)
  rw [Complex.ofReal_inv]
  exact (eq_inv_smul_iff₀ hn).mpr hh

end DOS

end Kondo
