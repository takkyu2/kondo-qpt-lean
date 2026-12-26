module

public import Kondo.FreePair

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B C F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}


theorem euclid_pair {u w : ℝ} (hn : 0 ≤ n) (he : a^2+b^2 = n^2) :
    u*a + w*b ≤ Real.sqrt (u^2+w^2) * n := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hn)
  rw [mul_pow,Real.sq_sqrt (by positivity),← he]
  linarith only [sq_nonneg (u*b-w*a)]

theorem triple_limit (hn : 0 ≤ n) (he : a^2 ≤ 3/4*n^2) :
    a ≤ Real.sqrt 3 * n / 2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  linarith

theorem mix_bound (v : d.Band s) (hn : 0 ≤ n)
    (he : a^2+b^2 = n^2) (hp : a^2 ≤ 3/4*n^2) :
    (1+s)*a+d.x*b ≤ d.x*(d.ell*n) := by
  have hc : Real.sqrt 3 * a + b ≤ 2*n := by
    have hx := euclid_pair (u := Real.sqrt 3) (w := 1) hn he
    rw [Real.sq_sqrt (by norm_num),one_mul,show (3:ℝ)+1^2=2^2 by norm_num,
      Real.sqrt_sq (by norm_num)] at hx
    exact hx
  have hb : 0 ≤ 1+s-Real.sqrt 3*d.x := by
    linarith [mul_le_mul_of_nonneg_right rt_ge v.hx.le,v.nn,v.hv]
  have hl := mul_le_mul_of_nonneg_left (triple_limit hn hp) hb
  have hh := mul_le_mul_of_nonneg_left hc v.hx.le
  have ht : (1+s)*a+d.x*b ≤ d.x*n/2+(1+s)*Real.sqrt 3*n/2 := by
    linarith only [hl,hh,congrArg (fun r => r*d.x*n) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  apply ht.trans
  have hf := mul_le_mul_of_nonneg_right
    (mul_le_mul v.um rt_ge (Real.sqrt_nonneg _) (by linarith [v.m_nn])) hn
  have hx : d.x/2 + rt*(1+d.m)/2 ≤ d.x*d.ell := by
    have h := v.cross
    have := v.hx
    field_simp at h
    linarith
  linarith only [hf,mul_le_mul_of_nonneg_right hx hn]

theorem Cover.QT (hc : Cover d i j F (usual d s)) (v : d.Band s)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 2) (hj : I j = 1) :
    Paid d o i j F I A d.ell := by
  have hj' : I j ≠ 2 := by simp [hj]
  have he := split_norm (bond_to_occ ho h ha hi)
  rw [QS_norm ho h (kept_Q ha hi) (kept_occ ha hj')] at he
  have hp := mix_bound v (vnorm_nn A) he (QT_to_P ho h (kept_T ha hj))
  apply hc.mixed_price v.toValid ho h ha hi hj'
  simp [usual,hi,hj,Tariff.edge,rate]
  linarith only [mul_le_mul_of_nonneg_left hp v.q_pos.le]

theorem Cover.QT_hide (hc : Cover d i j F (once s)) (v : d.Band s)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 2) (hj : I j = 1) : Paid d o i j F I A (49/20) := by
  have hx := v.hx
  have he := triple_limit (vnorm_nn A) (QT_to_P ho h (kept_T ha hj))
  have hq := v.skipT
  field_simp at hq
  have hn : Real.sqrt 3 ≤ 2*d.x*(49/20) := by linarith [rt_ge]
  apply hc.mixed_price v.toValid ho h ha hi (by simp [hj])
  simp [once,Tariff.edge,rate,hi,hj]
  have hm := mul_le_mul_of_nonneg_right hn (vnorm_nn A)
  linarith only [mul_le_mul_of_nonneg_left he v.q_pos.le,mul_le_mul_of_nonneg_left hm v.q_pos.le]

theorem Cover.QT_hide_free (hc : Cover d i j F (once s)) (v : d.Band s)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 2) (hj : I j = 1) (hf : Independent o i j I A) :
    Paid d o i j F I A (4/3) := by
  have hh := q_half ho h ha hi (by simp [hj]) (hf.left hi)
  apply hc.mixed_price v.toValid ho h ha hi (by simp [hj])
  simp [once,Tariff.edge,rate,hi,hj,hh.1]
  have he := v.skipMix
  have := v.hx
  field_simp at he
  linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg v.q_pos.le (vnorm_nn A))]

theorem Cover.Q0_hide (hc : Cover d i j F (once s)) (v : d.Valid)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 2) (hj : I j = 0) : Paid d o i j F I A (1/2) := by
  have hh := q_half ho h ha hi (by simp [hj]) (q0_fraction ho h ha hi hj)
  apply hc.mixed_price v ho h ha hi (by simp [hj])
  simp [once,Tariff.edge,rate,hi,hj,hh.1]
  exact le_of_eq (by ring)

theorem Cover.noMix {f : Bill} (hc : Cover d i j F f) (v : d.Valid)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 2) (hj : I j ≠ 2) (hl : f.left = 0) (hn : f.neither = 0) :
    Paid d o i j F I A 0 := by
  apply hc.mixed_price v ho h ha hi hj
  simp [hl,hn]

end Kondo
