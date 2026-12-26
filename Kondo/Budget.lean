module

public import Kondo.Interval

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Tariff


variable {d : Tariff} {s : ℝ}

theorem Valid.lo_band (v : d.Valid) : d.Band d.b := ⟨v,le_rfl,v.bm⟩
theorem Valid.hi_band (v : d.Valid) : d.Band d.m := ⟨v,v.bm,le_rfl⟩

theorem Band.sq_le (v : d.Band s) : s^2 ≤ d.m^2 := by
  exact pow_le_pow_left₀ v.nn v.hi _

theorem Band.skip_one_le (v : d.Band s) :
    d.skipOne s ≤ s/2+(d.rad-s)*(49/20)+d.m^2 := by
  unfold skipOne
  exact add_le_add_right v.sq_le _

theorem Band.skip_two_le (v : d.Band s) :
    d.skipTwo s ≤ (d.rad+d.m^2/4)/d.y := by
  unfold skipTwo
  exact div_le_div_of_nonneg_right (by linarith [v.nn,v.sq_le]) v.hy.le

theorem Band.indie_le (v : d.Band s) :
    d.space s + 2*rt*d.x*(1+s)+3*d.x^2 ≤ 4*d.y*d.indie := by
  rw [indie,mul_div_cancel₀ _ (by have := v.hy; positivity)]
  have := rt_pos
  have := v.hx
  gcongr
  · exact v.space_le
  · exact v.hi

theorem Band.return_one (v : d.Band s) :
    Real.sqrt ((1+s)^2+d.x^2) ≤ 49/20*d.y := by
  apply Real.sqrt_le_iff.mpr
  have := v.hy
  exact ⟨by positivity,le_trans
    (add_le_add_left (pow_le_pow_left₀ v.u_pos.le v.um _) _) v.skipQ⟩

theorem Band.bulk_le (v : d.Band s) : d.bulk s ≤ (9/2)*d.r := by
  rcases v.bm.eq_or_lt with he|hl
  · rw [le_antisymm (v.hi.trans he.ge) v.lo]
    exact v.bound0
  have he : (d.m-s)*d.bulk d.b + (s-d.b)*d.bulk d.m - (d.m-d.b)*d.bulk s =
      (d.m-d.b)*(d.m-s)*(s-d.b)*(d.c/d.y+d.indie) := by
    unfold bulk first mixQ space
    ring
  have hn := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hl.le)
    v.k_nn) (sub_nonneg.mpr v.lo))
    (add_nonneg (div_nonneg v.c_pos.le v.hy.le) v.indie_nn)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
  linarith only [he, hn, mul_le_mul_of_nonneg_left v.bound0 v.k_nn,
    mul_le_mul_of_nonneg_left v.bound1 (sub_nonneg.mpr v.lo)]

theorem Band.single_T (v : d.Band s) :
    d.y/d.x + s*(12/5) + d.skipOne s ≤ 59/20 := by
  apply le_trans _ v.boundT
  unfold skipOne
  linarith [v.hi,v.sq_le]

theorem Band.single_Q (v : d.Band s) :
    d.mixQ s + s*d.indie + d.skipOne s ≤ 59/20*(3/4) := by
  apply le_trans _ v.boundQ
  linarith only [v.skip_one_le,v.mix_le,mul_le_mul_of_nonneg_left v.indie_max v.nn]

theorem Band.both_T (v : d.Band s) :
    rt*d.y/d.x^2 + d.skipTwo s ≤ 59/20*2 :=
  (add_le_add_right v.skip_two_le _).trans v.boundTT

theorem Band.both_mix (v : d.Band s) :
    d.ell + d.skipTwo s ≤ 59/20*(1+3/4) :=
  (add_le_add_right v.skip_two_le _).trans v.boundTQ

theorem Band.both_Q (v : d.Band s) :
    d.QQ s + d.skipTwo s ≤ 59/20*(3/4+3/4) := by
  apply le_trans _ v.boundQQ
  unfold QQ skipTwo
  rw [sub_add_eq_add_sub,add_sub_assoc,← sub_div]
  exact add_le_add_right (div_le_div_of_nonneg_right (by linarith [v.sq_le]) v.hy.le) _

end Tariff

end Kondo
