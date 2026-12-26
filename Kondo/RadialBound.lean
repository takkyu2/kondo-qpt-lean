module

public import Kondo.RadialPhase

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


theorem scatter_first (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hu' : ‖1-u‖^2 ≤ 2) (hv' : ‖1-v‖^2 ≤ 2) :
    scatter 1 u v ≤ (3/2)*scatter 1 (u^2) (v^2) := by
  have hi := doubled norm_one hu
  have hj := doubled norm_one hv
  rw [one_pow] at hi hj
  have hk : ‖u-v‖ ≤ ‖1-u‖+‖1-v‖ := by
    rw [norm_sub_rev 1 u]
    exact norm_sub_le _ _ |>.trans' (show ‖u-v‖ ≤ ‖(u-1)-(v-1)‖ by rw [sub_sub_sub_cancel_right]) |>.trans
      (by rw [norm_sub_rev v])
  have hl : ‖u-v‖^2 ≤ 2*(‖1-u‖^2+‖1-v‖^2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hk 2,sq_nonneg (‖1-u‖-‖1-v‖)]
  unfold scatter
  rw [hi,hj]
  nlinarith only [hl,sq_nonneg ‖u^2-v^2‖,mul_le_mul_of_nonneg_left hu' (sq_nonneg ‖1-u‖),
    mul_le_mul_of_nonneg_left hv' (sq_nonneg ‖1-v‖)]

theorem pick (k : Torus N) :
    ∃ u v : ℂ, ‖u‖=1 ∧ ‖v‖=1 ∧ u^2=root k.1 ∧ v^2=root k.2 ∧
      scatter 1 u v ≤ (3/2)*(9-‖honeyF k‖^2) ∧
      scatter 1 u v*(4-scatter 1 u v) ≤ 9-‖honeyF k‖^2 := by
  obtain ⟨u,hu,he,hx⟩ := nearest (root_norm k.1)
  obtain ⟨v,hv,hf,hy⟩ := nearest (root_norm k.2)
  refine ⟨u,v,hu,hv,he,hf,?_⟩
  have ht := scatter_first hu hv hx hy
  have hr := scatter_dbl hu hv
  rw [he,hf,scatter_unit (root_norm _) (root_norm _)] at ht hr
  exact ⟨ht,hr⟩

end Radial

end Kondo
