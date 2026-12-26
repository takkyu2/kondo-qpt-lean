module

public import Kondo.Cover

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B C F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}


/-- Integrate a local bound with the unchanged exterior column weight. -/
theorem extend_pay (v : d.Valid) (I : Pattern V) (h : i ≠ j)
    (ha : a ≤ d.remote I i j * b) (hb : b ≤ d.edge (I i) (I j) * c) :
    a ≤ d.w I * c := by
  rw [d.w_split I h,mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left hb (v.remote_nn _ _ _))

def Paid (d : Tariff) (o : V → ℕ) (i j : V) (F : Op V) (I : Pattern V)
    (X : Op V) (a : ℝ) :=
  gaugeSum d.w (F * (bond o i j * X)) ≤ a * (d.w I * vacNorm X)

theorem Paid.flip (ha : Paid d o i j F I A a) : Paid d o j i F I A a := by
  rw [Paid,bond_symm]
  exact ha

theorem Paid.mono (v : d.Valid) (ha : Paid d o i j F I A a) (hab : a ≤ b) :
    Paid d o i j F I A b :=
  le_trans ha (mul_le_mul_of_nonneg_right hab (mul_nonneg (v.nonneg _) (vnorm_nn _)))

variable {f : Bill}

theorem Cover.single_price (hc : Cover d i j F f) (v : d.Valid)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i ≠ 2) (hj : I j ≠ 2)
    (he : f.neither * d.y * vacNorm (bond o i j * A) ≤
      d.edge (I i) (I j) * (a * vacNorm A)) :
    Paid d o i j F I A a := by
  rw [Paid,mul_left_comm]
  exact extend_pay v I h (hc.QQ v h (bond_far ho i j ha) (bond_to_Q ho h ha hi)
    (by rw [bond_symm]; exact bond_to_Q ho h.symm ha hj)) he

theorem Cover.mixed_price (hc : Cover d i j F f) (v : d.Valid)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 2) (hj : I j ≠ 2)
    (he : f.left * d.q * vacNorm (P i * (bond o i j * A)) +
      f.neither * (d.x*d.q) * vacNorm (T i * (bond o i j * A)) ≤
      d.edge (I i) (I j) * (a * vacNorm A)) :
    Paid d o i j F I A a := by
  rw [Paid,mul_left_comm]
  exact extend_pay v I h (hc.SQ v h (bond_far ho i j ha) (bond_to_occ ho h ha hi)
    (by rw [bond_symm]; exact bond_to_Q ho h.symm ha hj)) he

theorem Cover.dual_price (hc : Cover d i j F f) (v : d.Valid)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 2) (hj : I j = 2)
    (he : let X := bond o i j * A
          f.both * vacNorm (P i * P j * X) +
          f.right * d.x * vacNorm (T i * P j * X) +
          (f.left * d.x * vacNorm (P i * T j * X) +
          f.neither * d.x^2 * vacNorm (T i * T j * X)) ≤ d.y * (a * vacNorm A)) :
    Paid d o i j F I A a := by
  rw [Paid,mul_left_comm]
  apply extend_pay v I h (hc.SS v h (bond_far ho i j ha) (bond_to_occ ho h ha hi)
    (by rw [bond_symm]; exact bond_to_occ ho h.symm ha hj))
  simpa [hi,hj,Tariff.edge,rate,v.q_mul] using he

theorem Cover.usual_rev (hc : Cover d i j F (usual d s)) :
    Cover d j i F (usual d s) := hc.swap

theorem Cover.twice_rev (hc : Cover d i j F twice) : Cover d j i F twice := hc.swap

theorem Cover.T0 (hc : Cover d i j F (usual d s)) (v : d.Valid)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 1) (hj : I j = 0) : Paid d o i j F I A (d.y/d.x) := by
  apply hc.single_price v ho h ha (by simp [hi]) (by simp [hj])
  rw [bond_symm,PS_norm ho h.symm (kept_P ha hj)]
  simp only [hi,hj,Tariff.edge,usual,rate]
  norm_num
  have := v.hx
  exact le_of_eq (by field_simp)

theorem Cover.TT (hc : Cover d i j F (usual d s)) (v : d.Valid)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 1) (hj : I j = 1) : Paid d o i j F I A (rt*d.y/d.x^2) := by
  apply hc.single_price v ho h ha (by simp [hi]) (by simp [hj])
  have he : vacNorm (bond o i j * A) ≤ rt * vacNorm A := by
    apply le_of_sq_le_sq _ (mul_nonneg rt_pos.le (vnorm_nn _))
    rw [mul_pow]
    exact (tt_trivial ho h (by rw [mul_assoc,kept_T ha hj,kept_T ha hi])).trans
      (mul_le_mul_of_nonneg_right rt_sq (sq_nonneg _))
  have hx := v.hx
  simp [hi,hj,usual,Tariff.edge,rate]
  apply le_trans (mul_le_mul_of_nonneg_left he v.hy.le)
  exact le_of_eq (by field_simp)

theorem Cover.noQQ (hc : Cover d i j F f) (v : d.Valid)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i ≠ 2) (hj : I j ≠ 2) (hf : f.neither = 0) :
    Paid d o i j F I A 0 := by
  apply hc.single_price v ho h ha hi hj
  simp [hf]

end Kondo
