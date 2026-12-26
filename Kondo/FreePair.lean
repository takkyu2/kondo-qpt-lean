module

public import Kondo.ChargeCost

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B C F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}


structure Independent (o : V → ℕ) (i j : V) (I : Pattern V) (A : Op V) : Prop where
  full : vacNorm (bond o i j * A) = vacNorm A
  left : I i = 2 → quad (bond o i j * A) (P i) = (1/4:ℝ) * vacNorm A^2
  right : I j = 2 → quad (bond o i j * A) (P j) = (1/4:ℝ) * vacNorm A^2
  both : I i = 2 → I j = 2 →
    quad (bond o i j * A) (P i * P j) = (1/16:ℝ) * vacNorm A^2

theorem Independent.flip (h : i ≠ j) (hf : Independent o i j I A) :
    Independent o j i I A where
  full := by rw [bond_symm,hf.full]
  left hj := by rw [bond_symm,hf.right hj]
  right hi := by rw [bond_symm,hf.left hi]
  both hj hi := by rw [bond_symm,P_comm h.symm,hf.both hi hj]

theorem independent_product {η : V → ℝ} (ho : Function.Injective o) (h : i ≠ j)
    (hη : η i ≠ 0) (hp : Pure o I A) (hs : Scalar η A) (hi : I i ≠ 0)
    (hj : I j = 0) (hb : block J * B = B) :
    Independent o i j (overlay I J) (A * B) := by
  have ha := pure_input ho hη hp hs hi hj
  have h₁ : (overlay I J) i = I i := by simp [overlay,hi]
  have h₂ : (overlay I J) j = J j := by simp [overlay,hj]
  constructor
  · exact ha.iso ho h B
  · rw [h₁]
    intro he
    simpa [he] using ha.single ho h B
  · rw [h₂]
    intro he
    exact (ha.ratios ho h B (kept_Q hb he)).right
  · rw [h₁,h₂]
    intro he he'
    have ht := (ha.ratios ho h B (kept_Q hb he')).both
    rw [ht,ite_eq_left he]
    ring

theorem single_half (hn : 0 ≤ n) (hp : 0 ≤ a)
    (he : a^2 = 1/4*n^2) (hh : a^2+b^2 = n^2) :
    a = n/2 ∧ b ≤ rt*n/2 := by
  refine ⟨(sq_eq_sq₀ hp (by positivity)).mp (by linarith),?_⟩
  have := rt_pos
  apply le_of_sq_le_sq _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right rt_sq (sq_nonneg n)]

theorem q_half (ho : Function.Injective o) (h : i ≠ j)
    (ha : block I * A = A) (hi : I i = 2) (hj : I j ≠ 2)
    (hp : quad (bond o i j * A) (P i) = 1/4*vacNorm A^2) :
    vacNorm (P i * (bond o i j * A)) = vacNorm A/2 ∧
    vacNorm (T i * (bond o i j * A)) ≤ rt*vacNorm A/2 := by
  rw [quad_P] at hp
  apply single_half (vnorm_nn _) (vnorm_nn _) hp
  rw [split_norm (bond_to_occ ho h ha hi),QS_norm ho h (kept_Q ha hi) (kept_occ ha hj)]

theorem q0_fraction (ho : Function.Injective o) (h : i ≠ j)
    (ha : block I * A = A) (hi : I i = 2) (hj : I j = 0) :
    quad (bond o i j * A) (P i) = 1/4*vacNorm A^2 := by
  rw [quad_P,bond_symm]
  exact PQ_to_P ho h.symm (kept_P ha hj) (kept_Q ha hi)

theorem Cover.Q0 (hc : Cover d i j F (usual d s)) (v : d.Band s)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 2) (hj : I j = 0) : Paid d o i j F I A (d.mixQ s) := by
  have hj' : I j ≠ 2 := by simp [hj]
  obtain ⟨hp,ht⟩ := q_half ho h ha hi hj' (q0_fraction ho h ha hi hj)
  apply hc.mixed_price v.toValid ho h ha hi hj'
  simp [usual,hi,hj,Tariff.edge,rate,hp,Tariff.mixQ]
  linarith only [mul_le_mul_of_nonneg_left ht (mul_pos v.hx v.q_pos).le]

theorem Cover.QT_free (hc : Cover d i j F (usual d s)) (v : d.Band s)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 2) (hj : I j = 1) (hf : Independent o i j I A) :
    Paid d o i j F I A (((1+d.m)/d.x+rt)/2) := by
  have hj' : I j ≠ 2 := by simp [hj]
  obtain ⟨hp,ht⟩ := q_half ho h ha hi hj' (hf.left hi)
  apply hc.mixed_price v.toValid ho h ha hi hj'
  simp [usual,hi,hj,Tariff.edge,rate,hp]
  have he : d.q*d.x*((1+d.m)/d.x+rt) = d.q*(1+d.m)+d.q*d.x*rt := by
    have := v.hx
    field_simp
  linarith only [congrArg (fun x => x * vacNorm A) he,
    mul_le_mul_of_nonneg_left ht (mul_pos v.hx v.q_pos).le,
    mul_le_mul_of_nonneg_right v.um (mul_nonneg v.q_pos.le (vnorm_nn A))]

theorem Cover.TT_free (hc : Cover d i j F (usual d s)) (v : d.Valid)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 1) (hj : I j = 1) (hf : Independent o i j I A) :
    Paid d o i j F I A (d.y/d.x^2) := by
  apply hc.single_price v ho h ha (by simp [hi]) (by simp [hj])
  simp [hi,hj,usual,Tariff.edge,rate,hf.full]
  have := v.hx
  exact le_of_eq (by field_simp)

end Kondo
