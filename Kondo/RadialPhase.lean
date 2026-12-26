module

public import Kondo.RadialLength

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


theorem line (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u+v‖^2 + ‖u-v‖^2 = 4 := by
  have he : ‖u+v‖^2 + ‖u-v‖^2 = 2*‖u‖^2+2*‖v‖^2 := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.sub_re,Complex.sub_im]
    ring
  rw [he,hu,hv]
  norm_num

theorem doubled (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u^2-v^2‖^2 = ‖u-v‖^2 * (4-‖u-v‖^2) := by
  rw [sq_sub_sq,norm_mul,mul_pow,show 4-‖u-v‖^2 = ‖u+v‖^2 by linarith [line hu hv]]
  ring

theorem nearest (hu : ‖u‖=1) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ a^2=u ∧ ‖1-a‖^2 ≤ 2 := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq u (by decide : 0 < 2)
  have hm : ‖a‖=1 := by
    have ht := congrArg (norm : ℂ → ℝ) ha
    rw [norm_pow,hu] at ht
    nlinarith [norm_nonneg a]
  by_cases hs : ‖1-a‖^2 ≤ 2
  · exact ⟨a,hm,ha,hs⟩
  refine ⟨-a,by rwa [norm_neg],by rwa [neg_sq],?_⟩
  rw [sub_neg_eq_add]
  linarith [line norm_one hm]

theorem scatter_nn (a b c : ℂ) : 0 ≤ scatter a b c := by unfold scatter; positivity

theorem scatter_dbl (hu : ‖u‖=1) (hv : ‖v‖=1) :
    scatter 1 u v * (4-scatter 1 u v) ≤ scatter 1 (u^2) (v^2) := by
  have hu' := doubled norm_one hu
  have hv' := doubled norm_one hv
  rw [one_pow] at hu' hv'
  unfold scatter
  rw [hu',hv',doubled hu hv]
  nlinarith only [mul_nonneg (sq_nonneg ‖1-u‖) (sq_nonneg ‖1-v‖),
    mul_nonneg (sq_nonneg ‖1-u‖) (sq_nonneg ‖u-v‖),
    mul_nonneg (sq_nonneg ‖1-v‖) (sq_nonneg ‖u-v‖)]

end Radial

end Kondo
