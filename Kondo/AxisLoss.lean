module

public import Kondo.AxisPower
public import Kondo.RevCap
public import Kondo.RevKernel

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Axis

open Real DOS Reverse Bloch Coil
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d r t : ℝ} {u a z c w : ℂ}


theorem tiny_sq (hs : 0 < s) : tiny s^2 ≤ 0.00000000000000001*Reverse.w 0 s := by
  rw [tiny,Reverse.w,pow_zero,div_pow,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hs,sq_nonneg s]

theorem absorb {x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hh : x ≤ y+16*tiny s) :
    x^2 ≤ 1.001*y^2 + 0.000000001*Reverse.w 0 s := by
  linarith only [pow_le_pow_left₀ hx hh 2,sq_nonneg (y-16000*tiny s),
    tiny_sq hs, w_pos 0 s]

theorem absorb2 {x y z : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    (hh : x ≤ 0.225*y+1.112*z+16*tiny s) :
    x^2 ≤ 0.102*y^2 + 2.48*z^2 + 0.000000001*Reverse.w 0 s := by
  linarith only [absorb hs hx hh,sq_nonneg (0.225*y-1.112*z),sq_nonneg y,sq_nonneg z]

open MeasureTheory Set Levels

theorem pass_w (hd : 0 < d) : tails d (Reverse.w 0) ≤ 1 := by
  have h1 := setIntegral_mono_set (w_int 0) (Eventually.of_forall fun s => (w_pos 0 s).le)
    (Eventually.of_forall (Ioi_subset_Ioi hd.le))
  rw [w_integral,wall_zero] at h1
  have h2 : 0 ≤ ∫ s in Ioi (2*d), Reverse.w 0 s := integral_nonneg fun s => (w_pos 0 s).le
  rw [tails,Nat.cast_ofNat,div_le_iff₀ pi_pos]
  linarith only [h1,h2,pi_pos]

variable {i j k l : Honey L}

theorem pass (hd : 0 < d) (r t : ℝ)
    (hh : ∀ s, d < s → pole i j s ≤ r*pole k j s+t*pole l j s +
      0.000000001*Reverse.w 0 s) :
    freeK (honeyJ L) d j i ≤ r*freeK (honeyJ L) d j k+t*freeK (honeyJ L) d j l+0.000000001 := by
  have h1 := (pole_int hd k j).const_mul r
  have h2 := (pole_int hd l j).const_mul t
  have h3 := ((w_int 0).mono_set (Ioi_subset_Ioi hd.le)).const_mul 0.000000001
  have he := tails_nonneg hd (((h1.add h2).add h3).sub (pole_int hd i j))
    (fun s hs => sub_nonneg.mpr (hh s hs))
  erw [tails_sub hd ((h1.add h2).add h3) (pole_int hd i j),
    tails_add hd (h1.add h2) h3,tails_add hd h1 h2,tails_scale,tails_scale,tails_scale,
    pole_eq,pole_eq,pole_eq] at he
  linarith only [he,pass_w hd]

end Axis

end Kondo
