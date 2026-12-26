module

public import Kondo.Tariff

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Tariff


variable {d : Tariff} {s : ℝ}

structure Band (d : Tariff) (s : ℝ) : Prop extends d.Valid where
  lo : d.b ≤ s
  hi : s ≤ d.m

theorem Valid.z_pos (v : d.Valid) : 0 < d.z := lt_of_lt_of_le zero_lt_one v.hz

theorem Valid.c_pos (v : d.Valid) : 0 < d.c := by
  unfold c
  have := v.z_pos
  have := v.hy
  positivity

theorem Valid.b_nn (v : d.Valid) : 0 ≤ d.b :=
  mul_nonneg (sub_nonneg.mpr v.hz) v.c_pos.le

theorem Valid.r_eq (d : Tariff) : d.r = d.m - d.b := by
  unfold r m b
  ring

theorem Valid.bm (v : d.Valid) : d.b ≤ d.m := sub_nonneg.mp ((Valid.r_eq d) ▸ v.hr)

theorem Valid.m_nn (v : d.Valid) : 0 ≤ d.m := v.b_nn.trans v.bm
theorem Valid.q_pos (v : d.Valid) : 0 < d.q := Real.sqrt_pos.mpr v.hy
theorem Valid.q_sq (v : d.Valid) : d.q ^ 2 = d.y := Real.sq_sqrt v.hy.le
theorem Valid.q_mul (v : d.Valid) : d.q * d.q = d.y := (sq _).symm.trans v.q_sq
theorem Valid.rad_nn (v : d.Valid) : 0 ≤ d.rad :=
  v.m_nn.trans (sub_le_self _ v.c_pos.le)

theorem Valid.single_nn (v : d.Valid) : 0 ≤ d.single := by
  unfold single mixQ
  have := rt_pos
  have := v.m_nn
  have := v.hx
  positivity

theorem Valid.indie_nn (v : d.Valid) : 0 ≤ d.indie := by
  apply le_trans _ v.oneTT
  unfold costT
  have := v.hy
  positivity

theorem Valid.ell_nn (v : d.Valid) : 0 ≤ d.ell := by
  apply le_trans _ v.cross
  have := rt_pos
  have := v.m_nn
  have := v.hx
  positivity

theorem Valid.base_nn (v : d.Valid) : 0 ≤ d.base := by
  apply nonneg_of_mul_nonneg_left _ v.hy
  have hh : 0 ≤ d.disc := v.m_nn.trans v.disc_min
  exact (mul_nonneg rt_pos.le (sq_nonneg _)).trans (sub_nonneg.mp hh)

theorem Band.nn (v : d.Band s) : 0 ≤ s := v.b_nn.trans v.lo
theorem Band.p_nn (v : d.Band s) : 0 ≤ d.rad-s := sub_nonneg.mpr
  (v.hi.trans (sub_le_self _ v.c_pos.le))

theorem Band.k_nn (v : d.Band s) : 0 ≤ d.m-s := sub_nonneg.mpr v.hi
theorem Band.um (v : d.Band s) : 1+s ≤ 1+d.m := by linarith [v.hi]
theorem Band.u_pos (v : d.Band s) : 0 < 1+s := by linarith [v.nn]
theorem Band.space_one (v : d.Band s) : 1 ≤ d.space s := by
  unfold space
  nlinarith [v.nn,v.p_nn]

theorem space_diff (d : Tariff) (s : ℝ) :
    d.space d.m - d.space s = (d.m-s)*(1+s+d.m) := by unfold space; ring

theorem Band.space_le (v : d.Band s) : d.space s ≤ d.space d.m := by
  rw [← sub_nonneg,space_diff]
  exact mul_nonneg v.k_nn (add_nonneg v.u_pos.le v.m_nn)

theorem Band.mix_le (v : d.Band s) : d.mixQ s ≤ d.single := by
  unfold single mixQ
  linarith [v.hi]

theorem Band.mix_nn (v : d.Band s) : 0 ≤ d.mixQ s := by
  unfold mixQ
  have := rt_pos
  have := v.nn
  have := v.hx
  positivity

theorem Band.first_nn (v : d.Band s) : 0 ≤ d.first s :=
  div_nonneg (add_nonneg (sub_nonneg.mpr v.space_one)
    (mul_nonneg rt_pos.le (sq_nonneg _))) v.hy.le

theorem Band.skipOne_nn (v : d.Band s) : 0 ≤ d.skipOne s := by
  unfold skipOne
  have := v.nn
  have := v.p_nn
  positivity

theorem Band.skipTwo_nn (v : d.Band s) : 0 ≤ d.skipTwo s :=
  div_nonneg (add_nonneg v.p_nn (by positivity)) v.hy.le

theorem Band.disc_bound (v : d.Band s) :
    d.space s^2+(2*d.x*(1+s))^2 ≤ (d.disc-(d.m-s))^2 := by
  have hl : (d.m-s)*(d.space d.m + 1)*(1+d.m) ≤
      (d.m-s)*(d.space d.m + d.space s)*(1+s+d.m) := by
    have hm := v.space_one.trans v.space_le
    have h0 := v.k_nn
    have h1 := v.m_nn
    have h2 := v.nn
    have h3 : 0 ≤ d.space d.m := by linarith
    have h4 : 0 ≤ d.space s := by linarith [v.space_one]
    gcongr <;> linarith [v.space_one]
  have hu := mul_le_mul_of_nonneg_left
    (show (2:ℝ) ≤ (1+s)+(1+d.m) by linarith [v.nn,v.m_nn])
    (mul_nonneg v.k_nn (show 0 ≤ 4*d.x^2 by positivity))
  have ht := mul_le_mul_of_nonneg_left v.disc_inc v.k_nn
  have hdiff := congrArg (fun a => (d.space d.m + d.space s)*a) (space_diff d s)
  linarith only [hl,hu,ht,hdiff,v.disc_sq,sq_nonneg (d.m-s)]

theorem Band.qq_sqrt (v : d.Band s) :
    Real.sqrt (d.space s^2+(2*d.x*(1+s))^2) + rt*d.x^2 ≤ d.QQ s*d.y := by
  have he : d.QQ s*d.y = d.disc-(d.m-s)+rt*d.x^2 := by
    rw [QQ,disc,sub_mul,div_mul_cancel₀ _ v.hy.ne']
    ring
  rw [he]
  gcongr
  exact Real.sqrt_le_iff.mpr ⟨by linarith [v.disc_min,v.nn],v.disc_bound⟩

theorem Band.qq_nn (v : d.Band s) : 0 ≤ d.QQ s := by
  apply nonneg_of_mul_nonneg_left _ v.hy
  exact le_trans (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg rt_pos.le (sq_nonneg _)))
    v.qq_sqrt

theorem Band.qq_max (v : d.Band s) : d.QQ s ≤ d.base :=
  sub_le_self _ (div_nonneg v.k_nn v.hy.le)

end Tariff

end Kondo
