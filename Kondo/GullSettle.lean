module

public import Kondo.GullUnits
public import Kondo.GullRule

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gull

open Real

variable {h l n m k i j z : ℕ} {a b c d p r t w x y u v : ℝ}

theorem share_val (hl : 4*l ≤ S) :
    share (frac l) = ((H-10*l:ℕ):ℝ)/(H:ℝ) := by
  have he : 10*l ≤ H := by unfold H; omega
  rw [share,frac,Nat.cast_sub he,H]
  push_cast
  have := s_pos
  field_simp
  ring

theorem cash (hl : 4*l ≤ S)
    (hv : 1000000*V^2*(H-10*l)^2+rate l*(H-10*l)*H*m ≤ 169*S*l*1000000*m) :
    share (frac l)^2 + rate l/1000000 * share (frac l) * ((m:ℝ)/(V:ℝ)^2) ≤
      frac l * ((m:ℝ)/(V:ℝ)^2) := by
  rw [share_val hl,frac]
  generalize H-10*l = w at hv ⊢
  unfold H at hv ⊢
  have ht : (1000000:ℝ)*(V:ℝ)^2*(w:ℝ)^2+(rate l:ℝ)*w*(13*(S:ℝ))*m ≤
      169*(S:ℝ)*l*1000000*m := by exact_mod_cast hv
  push_cast
  have := s_pos
  have hv' := v_pos
  field_simp
  linarith only [ht]

theorem rate_rule (hy : 0 ≤ y) (hl : frac l ≤ y) :
    cost y ^ 2 * (y-(rate l:ℝ)/1000000*take y) ≤ take y^2 := by
  rw [rate]
  split
  · rename_i h
    have he : 0.01 ≤ frac l := by
      apply (le_div_iff₀ s_pos).mpr
      linarith only [show (S:ℝ) ≤ 100*l by exact_mod_cast h]
    rw [show (((2600:ℕ):ℝ)/1000000) = 0.0026 by norm_num]
    exact sharp (he.trans hl)
  rw [show (((3375:ℕ):ℝ)/1000000) = 0.003375 by norm_num]
  exact safe hy

theorem settle (hy : 0 ≤ y) (hu : y ≤ 1/4) (hl : l ≤ y*S) (hv : payable l m) :
    cost y ^ 2 ≤ (m:ℝ)/(V:ℝ)^2 := by
  rcases hv with h|h
  · refine (cap hy).trans ((le_div_iff₀ (pow_pos v_pos 2)).mpr ?_)
    exact_mod_cast h
  have ha : frac l ≤ y := (div_le_iff₀ s_pos).mpr hl
  have hb : 4*l ≤ S := by
    have he := (div_le_iff₀ s_pos).mp (ha.trans hu)
    exact_mod_cast (show 4*(l:ℝ) ≤ S by linarith)
  have hw : 0 < share (frac l) := by unfold share; norm_num; linarith
  have hs := (parts hy).2.1.trans (max_le hw.le
    (show share y ≤ share (frac l) by unfold share; norm_num; linarith))
  exact dominates hy hw hs (by positivity) (by positivity) (rate_rule hy ha)
    ((cash hb h).trans (mul_le_mul_of_nonneg_right ha (by positivity)))

end Gull

end Kondo
