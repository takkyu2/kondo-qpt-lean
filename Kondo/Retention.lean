module

public import Kondo.ReturnTrip

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}
  {C D E : Table V} {η : V → ℝ}

variable {K : V → V → ℝ} {g u : ℝ} {M : Type} [Fintype M] {next : V → M → V}


def trimmed (C : Table V) (i j : V) : Op V := (1-block 0) * post C i j

theorem Cluster.post_blank (ho : Function.Injective o) (hc : Cluster o C)
    (h : i ≠ j) :
    post C i j * (bond o i j * block 0) = bond o i j * block 0 := by
  have ha := dipole_hit ho h
  rw [hc.post_live ho j ha (i := i) (by simp),sub_mul,one_mul,
    hc.no_one i ha (i := j) (by simp),sub_zero]

theorem Window.trim (hw : Window d s C i j) (ho : Function.Injective o)
    (hc : Cluster o C) :
    Cover d i j (trimmed C i j) (Kondo.usual d s) :=
  (hw.usual ho hc).cut hw.band.toValid

theorem Window.trim_vac (hw : Window d s C i j) (ho : Function.Injective o)
    (hc : Cluster o C) :
    gaugeSum d.w (trimmed C i j * block 0) ≤ d.space s - 1 := by
  have he : trimmed C i j * block 0 =
      (1-block 0) * (Kondo.post C i j - 1) * block 0 := by
    conv_rhs => rw [mul_sub,mul_one,sub_mul,sub_mul (1:Op V) _ (block 0),one_mul,block_sq,sub_self,sub_zero]
    rfl
  rw [he,gauge_right_vac]
  exact ((control_cut hw.band.toValid V).compose (hw.post_extra ho hc) zero_le_one).vacuum
    (hw.band.factor V) |>.trans (by rw [one_mul])

omit [Fintype M] in
theorem Window.return_budget (hw : Window d s C i j) (ho : Function.Injective o)
    (hc : Cluster o C) (G : Shell K next) (h : K i j ≠ 0) (hg : 3*d.z ≤ g) (hu : 0 ≤ u) :
    gaugeSum d.w (trimmed C i j * (bond o i j * twoEnds (seed o K g u) i j)) ≤
    d.c * d.first s := by
  have v := hw.band
  have h0 : 0 < g := by linarith [v.z_pos]
  have he : 0 < 3*g/2+u := by positivity
  rw [← gauge_right_vac,mul_assoc,mul_assoc (bond o i j),G.seed_joint ho h g u,
    mul_smul_comm,mul_smul_comm,gauge_scale,abs_mul,abs_neg,abs_inv,abs_of_pos he,
    G.edge_unit h,mul_one,trip_returns ho hw.ne,mul_add]
  have ha := hw.trim_vac ho hc
  have hb := pay_trip ho hw.ne v.toValid (hw.trim ho hc)
  have ht := mul_le_mul_of_nonneg_left ((gauge_add v.nonneg _ _).trans (add_le_add ha hb))
    (inv_pos.mpr he).le
  apply ht.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (v.seed_ratio hg hu) v.first_nn)
  have := v.hy
  unfold Tariff.first
  exact le_of_eq (by field_simp)

theorem seed_front_only (ho : Function.Injective o) (G : Shell K next)
    (hz : (Fintype.card M:ℝ) = d.z) (hg : 3*d.z ≤ g) (hu : 0 ≤ u)
    (h : K i j ≠ 0) (v : d.Band s) (hf : Cover d i j F (usual d s)) :
    gaugeSum d.w (F * (bond o i j * oneEnd (seed o K g u) i j)) ≤ d.b * d.mixQ s := by
  let D := seed o K g u
  have hd := seed_cluster ho K g u
  have he (I : Pattern V) (hi : I ∈ side i j) :
      Paid d o i j F I (D I * block 0) (d.mixQ s*units (I i)) := by
    obtain ⟨hu,hj⟩ := side_iff.mp hi
    by_cases hh : D I * block 0 = 0
    · exact Paid.vanish (by rw [hh,vnorm_zero])
    obtain ⟨k,_,hk⟩ := seed_locate ho G.refl G.noLoop hu hh
    have ht : I i = 2 := by rw [hk,dipole_l]
    rw [ht,units_Q,mul_one]
    exact hf.Q0 v ho (G.edge_ne h) (hd.pure I).on_vac ht hj
  apply (collect_vac v.toValid hd (side i j) (fun I => d.mixQ s*units (I i)) he).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (G.seed_one v.toValid ho hz hg hu h) v.mix_nn)
  rw [← side_total,Finset.sum_mul]
  exact sum_le_sum fun I _ => le_of_eq (by ring)

end Kondo
