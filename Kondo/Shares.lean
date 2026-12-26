module

public import Kondo.MixCharge

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B C F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}


structure Shares (i j : V) (X : Op V) (r : ℝ) : Prop where
  pt : vacNorm (P i * P j * X)^2 + vacNorm (P i * T j * X)^2 = r^2
  tp : vacNorm (T i * P j * X) = vacNorm (P i * T j * X)
  tt : vacNorm (T i * T j * X)^2 = 2*r^2 + vacNorm (P i * P j * X)^2

theorem split_occ2 (h : i ≠ j) (hi : occ i * X = X) (hj : occ j * X = X)
    (hf : ChannelsQQ i j X r) : Shares i j X r := by
  have hp : P i * T j = T j * P i := by
    rw [← partAt_one]
    exact disjoint_sites h _ _
  have hq : occ j * T i = T i * occ j := by
    rw [occ_site,← partAt_one]
    exact disjoint_sites h.symm _ _
  have hu := split_norm (show occ i * (P j * X) = P j * X by
    rw [← mul_assoc,← P_occ_comm h.symm,mul_assoc,hi])
  have hv := split_norm (show occ j * (P i * X) = P i * X by
    rw [← mul_assoc,← P_occ_comm h,mul_assoc,hj])
  have hw := split_norm (show occ j * (T i * X) = T i * X by
    rw [← mul_assoc,hq,mul_assoc,hj])
  rw [← mul_assoc,← mul_assoc (T i),← quad_P,hf.right] at hu
  rw [← mul_assoc,← mul_assoc (T j),← P_comm h,← hp,← quad_P,hf.left] at hv
  rw [← mul_assoc,← mul_assoc (T j),← T_comm h] at hw
  have hh : P j * T i = T i * P j := by
    rw [← partAt_one]
    exact disjoint_sites h.symm _ _
  rw [hh] at hw
  have he := split_norm hi
  rw [← quad_P,hf.left,hf.full] at he
  exact ⟨hv, (sq_eq_sq₀ (vnorm_nn _) (vnorm_nn _)).mp (by linarith), by linarith⟩

theorem qq_shares (ho : Function.Injective o) (h : i ≠ j)
    (ha : block I * A = A) (hi : I i = 2) (hj : I j = 2) :
    Shares i j (bond o i j * A) (vacNorm (etaProj i j * A)) :=
  split_occ2 h (bond_to_occ ho h ha hi)
    (by rw [bond_symm]; exact bond_to_occ ho h.symm ha hj)
    (QQ_channels ho h (by rw [mul_assoc,kept_Q ha hj,kept_Q ha hi]))

theorem Shares.upper (hs : Shares i j X r) (hr : 0 ≤ r) :
    vacNorm (T i * T j * X) ≤ rt*r := by
  apply le_of_sq_le_sq _ (mul_nonneg rt_pos.le hr)
  rw [mul_pow,hs.tt]
  linarith [hs.pt, sq_nonneg (vacNorm (P i * T j * X)),
    mul_le_mul_of_nonneg_right rt_sq (sq_nonneg r)]

theorem Shares.price (v : d.Band s) (hs : Shares i j X r) (hr : 0 ≤ r) :
    d.space s * vacNorm (P i * P j * X) +
      (1+s)*d.x * vacNorm (T i * P j * X) +
      ((1+s)*d.x * vacNorm (P i * T j * X) +
       d.x^2 * vacNorm (T i * T j * X)) ≤ d.y * (d.QQ s * r) := by
  rw [hs.tp]
  have he := euclid_pair (u := d.space s) (w := 2*d.x*(1+s)) hr hs.pt
  linarith only [he,mul_le_mul_of_nonneg_left (hs.upper hr) (sq_nonneg d.x),
    mul_le_mul_of_nonneg_right v.qq_sqrt hr]

theorem Shares.skip_left (v : d.Band s) (hs : Shares i j X r) (hr : 0 ≤ r) :
    (1+s) * vacNorm (P i * P j * X) + d.x * vacNorm (P i * T j * X) ≤
    d.y * (49/20 * r) := by
  have he := euclid_pair (u := 1+s) (w := d.x) hr hs.pt
  linarith only [he,mul_le_mul_of_nonneg_right v.return_one hr]

theorem Shares.skip_both (hs : Shares i j X r) (hr : 0 ≤ r) :
    vacNorm (P i * P j * X) ≤ r := by
  apply le_of_sq_le_sq _ hr
  linarith [hs.pt,sq_nonneg (vacNorm (P i * T j * X))]

structure Fourth (i j : V) (X : Op V) (n : ℝ) : Prop where
  pp : vacNorm (P i * P j * X) = n/4
  pt : vacNorm (P i * T j * X) ≤ rt*n/4
  tp : vacNorm (T i * P j * X) = vacNorm (P i * T j * X)
  tt : vacNorm (T i * T j * X) = 3*n/4

theorem fourth (ho : Function.Injective o) (h : i ≠ j)
    (ha : block I * A = A) (hi : I i = 2) (hj : I j = 2)
    (hf : Independent o i j I A) : Fourth i j (bond o i j * A) (vacNorm A) := by
  have hs := qq_shares ho h ha hi hj
  have he := hf.both hi hj
  rw [quad_proj _ (pp_trans h) (pp_sq h)] at he
  have hm := (QQ_channels ho h (A := A)
    (by rw [mul_assoc,kept_Q ha hj,kept_Q ha hi])).full
  rw [hf.full] at hm
  have hn := vnorm_nn A
  have := rt_pos
  refine ⟨(sq_eq_sq₀ (vnorm_nn _) (by positivity)).mp (by linarith),?_,hs.tp,
    (sq_eq_sq₀ (vnorm_nn _) (by positivity)).mp (by linarith [hs.tt])⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow]
  linarith [hs.pt,mul_le_mul_of_nonneg_right rt_sq (sq_nonneg (vacNorm A))]

end Kondo
