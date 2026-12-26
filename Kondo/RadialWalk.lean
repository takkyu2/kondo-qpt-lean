module

public import Kondo.RadialRate
public import Kondo.HoneyKernel
public import Kondo.RealVec

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


open Diffusion Trinomial

variable {V : Type} [Fintype V] [DecidableEq V] {T : Matrix V V ℝ}
  {K U J : V → V → ℝ} {η e τ : V → ℝ} {D d : ℝ} {L : ℕ}

theorem action_norm (hg : Graph J η T) (he : Joint.Bands K T U e τ) (i : V) :
    Flow.size (T *ᵥ U i)^2 = τ i := by
  have ha : U i ⬝ᵥ U i = 1 := (he.1.1 i i).trans (by simp)
  have ht : U i ⬝ᵥ (T^2 *ᵥ U i) = τ i := by
    rw [he.2,dotProduct_smul,smul_eq_mul,ha,mul_one]
  rw [sq,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,hg.sym,Flow.dot_sq] at ht
  exact ht

theorem walk_gap (hg : Graph J η T) (he : Joint.Bands K T U e τ) (i : V) :
    1-√(τ i) ≤ Diffusion.energy T (U i) := by
  have ha : U i ⬝ᵥ U i = 1 := (he.1.1 i i).trans (by simp)
  have hb : Flow.size (U i) = 1 := by rw [Flow.dot_sq] at ha; nlinarith [Flow.nonneg (U i)]
  have hc : Flow.size (T *ᵥ U i) = √(τ i) := by
    rw [← action_norm hg he i,sqrt_sq (Flow.nonneg _)]
  have ht := Flow.dot_le (U i) (T *ᵥ U i)
  rw [hb,hc,one_mul] at ht
  rw [Diffusion.energy,sub_mulVec,one_mulVec,dotProduct_sub,ha]
  exact sub_le_sub_left ((le_abs_self _).trans ht) _

theorem edge_gap (hg : Graph J η T) (he : Joint.Bands K T U e τ)
    (hk : ∀ i j, K i j = K j i) (hb : ∀ i j, 0.01949*(J i j)^2 ≤ K i j) (i : V) :
    0.05847*(1-√(τ i)) ≤ e i := by
  have hx : 0.17541 * Arrows.cost J (field J (U i)) ≤ 2*e i := by
    rw [← he.1.energy hk,Arrows.cost,Finset.mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [Arrows.row,Finset.mul_sum]
    refine sum_le_sum fun b _ => ?_
    have hy := mul_le_mul_of_nonneg_right (hb a b) (sq_nonneg (U i a - U i b))
    by_cases hz : J a b = 0
    · simp only [hz,zero_mul,ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true] at hy ⊢
      linarith
    simp only [field,ite_eq_right hz]
    linarith only [hy]
  rw [hg.amount] at hx
  linarith only [hx,walk_gap hg he i]

end Radial

end Kondo
