module

public import Kondo.GullUnits
public import Kondo.GullZone

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gull

open Real

variable {h l n m k i j z : ℕ} {a b c d p r t w x y u v : ℝ}

theorem outer_fit (hw : 100*h*S^3+73*z^4 ≤ 128*z^2*Q) :
    frac h ≤ (1.28-0.73*frac z^2)*frac z^2 := by
  unfold Q at hw
  have hh : (100:ℝ)*h*S^3+73*z^4 ≤ (128:ℝ)*z^2*S^2 := by exact_mod_cast hw
  have := s_pos
  unfold frac
  field_simp
  linarith only [hh]

theorem inner_fit (hw : 100*h*(S+z)+29*z^2 ≤ 69*S*z) :
    frac h ≤ Spring.slope (frac z)*frac z := by
  have hh : 100*(h:ℝ)*(S+z)+29*z^2 ≤ 69*(S:ℝ)*z := by exact_mod_cast hw
  have := s_pos
  unfold Spring.slope frac
  field_simp
  linarith only [hh]

theorem upper_fit (hz : Zone y t) (hy : y ≤ frac h) (hu : 4*h ≤ S)
    (hl : S ≤ 20000*z) (hf : fit h z) :
    √(1-t) ≤ frac z := by
  rcases hf with hh|⟨ha,hb,hc⟩
  · apply shell hz _ (frac_nn _) (hy.trans (outer_fit hh))
    refine hy.trans ((div_le_iff₀ s_pos).mpr ?_)
    linarith only [show 4*(h:ℝ) ≤ S by exact_mod_cast hu]
  apply inner hz _ _ _ (hy.trans (inner_fit hc))
  · refine hy.trans ((div_le_iff₀ s_pos).mpr ?_)
    linarith only [show 1000*(h:ℝ) ≤ 155*S by exact_mod_cast ha]
  · apply (le_div_iff₀ s_pos).mpr
    linarith only [show (S:ℝ) ≤ 20000*z by exact_mod_cast hl]
  apply (div_le_iff₀ s_pos).mpr
  linarith only [show 5*(z:ℝ) ≤ 2*S by exact_mod_cast hb]

theorem cell_wave (hz : Zone y t) (hc : cell l h z) (hy : y*S ≤ h) :
    wave (Q-z^2) ≤ t := by
  obtain ⟨_,hu,hz',hs,hf,_⟩ := hc
  have he := upper_fit hz ((le_div_iff₀ s_pos).mpr hy) hu hz' hf
  have ht := pow_le_pow_left₀ (sqrt_nonneg _) he 2
  rw [sq_sqrt (sub_nonneg.mpr hz.2.1)] at ht
  have hh : z^2 ≤ Q := Nat.pow_le_pow_left hs _
  rw [wave,Nat.cast_sub hh,sub_div,div_self q_pos.ne',Q,Nat.cast_pow,Nat.cast_pow,← div_pow]
  exact sub_le_comm.mp ht

end Gull

end Kondo
