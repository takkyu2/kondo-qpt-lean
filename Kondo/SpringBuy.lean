module

public import Kondo.SpringConstants

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Spring

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


variable {t : ℝ}
theorem buy (ht : 1/20000 ≤ t) (hl : t ≤ 0.4) (hm : 400000000000 ≤ m) (hv : m < N) :
    reserve t/t ≤ spreadFee N m (1.088*t) ∧
    reserve t/t*(0.2*t) ≤ meanFee N m (1.088*t) := by
  have ht' : 0 < t := by linarith
  have hh : 1/20000 ≤ 1.088*t := by linarith
  have hb : 1.088*t ≤ 0.44 := by linarith
  have hw : 161 < N := by omega
  constructor
  · rw [div_le_iff₀ ht']
    have hf := fees hv hm hh hb
    unfold reserve
    linarith only [hf,ht']
  rw [show reserve t/t*(0.2*t)=reserve t*0.2 by field_simp]
  apply le_trans _ (Spring.mean_bound hw (by omega) (by positivity) hb)
  unfold reserve
  linarith

theorem narrow (ht : 0 ≤ t) (hl : t ≤ 0.4) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hx : 9-‖1+u^2+v^2‖^2=9*t^2) (hb : scatter 1 u v ≤ 3/2*(9*t^2)) :
    scatter 1 u v ≤ 2*(1.088*t)^2 ∧ scatter 1 u v ≤ 2*(1.1*t)^2 := by
  have he := scatter_dbl hu hv
  rw [hx] at he
  have hy : scatter 1 u v ≤ 2*(1.088*t)^2 :=
    size_scatter (scatter_nn _ _ _) ht (by linarith) (by norm_num) (by norm_num)
      (by linarith only [pow_le_pow_left₀ ht hl 2]) (by linarith) he
  exact ⟨hy,hy.trans (by gcongr; norm_num)⟩

end Spring

end Kondo
