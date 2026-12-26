module

public import Kondo.AxisFrame
public import Kondo.RevBound

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Axis

open Real DOS Reverse Bloch Coil
open scoped ComplexConjugate

variable {N n m p q L : ℕ} {h s d r t : ℝ} {u a z c w : ℂ}


structure Wide (N : ℕ) (s : ℝ) : Prop where
  box : 10000000 ≤ N
  pos : 0 < s
  large : 1000000 ≤ (N:ℝ)*s

theorem wide_of_size (hd : Size L d) (hs : d < s) : Wide (L+3) s := by
  refine ⟨hd.box,hd.pos.trans hs,?_⟩
  push_cast
  exact hd.large.trans (mul_le_mul_of_nonneg_left hs.le (by positivity))

theorem Wide.budget (hw : Wide N s) (hn : n = N/10) : 90000 ≤ (n:ℝ)*s := by
  have hv := hw.box
  have hh : (9:ℝ)*N ≤ 100*n := by exact_mod_cast (by omega : 9*N ≤ 100*n)
  linarith only [mul_le_mul_of_nonneg_right hh hw.pos.le,hw.large]

theorem Wide.small (hw : Wide N s) (hr : 0 ≤ r) (ht : r ≤ 1/(1+s))
    (hm : N ≤ 4*m) : r^m ≤ 0.000000001/(1+s) := by
  have hv := hw.box
  have hs := hw.pos
  let k := N/10
  have he : 2*k+1 ≤ m := by unfold k; omega
  have hx : 90000 ≤ (1+s)^k := by
    have h0 := one_add_mul_le_pow (show -2 ≤ s by linarith) k
    linarith only [h0,hw.budget (show k=N/10 from rfl)]
  have hp : 90000^2*(1+s) ≤ (1+s)^m := by
    apply le_trans _ (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 1+s) he)
    rw [pow_succ (1+s),mul_comm 2 k,pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx 2) (by positivity)
  apply le_trans (pow_le_pow_left₀ hr ht m)
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hp,hs]

def tiny (s : ℝ) := 0.000000001/(1+s)
theorem tiny_pos (hs : 0 < s) : 0 < tiny s := by unfold tiny; positivity
theorem tiny_cap (hs : 0 < s) : tiny s ≤ 0.000000001 := by
  unfold tiny
  rw [div_le_iff₀ (by positivity)]
  linarith

end Axis

end Kondo
