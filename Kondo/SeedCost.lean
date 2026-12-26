module

public import Kondo.Seed

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}
  {C D E : Table V} {η : V → ℝ}

variable {K : V → V → ℝ} {g u : ℝ} {M : Type} [Fintype M] {next : V → M → V}


namespace Shell

section
omit [Fintype V] [Fintype M]

theorem edge_ne (G : Shell K next) (h : K i j ≠ 0) : i ≠ j := by
  rintro rfl
  exact h (G.noLoop i)

theorem edge_unit (G : Shell K next) (h : K i j ≠ 0) : |K i j| = 1 := by
  obtain ⟨a,rfl⟩ := G.cover i j h
  exact G.unit i a

theorem adj (G : Shell K next) (i : V) (a : M) : K i (next i a) ≠ 0 :=
  abs_pos.mp (by rw [G.unit i a]; norm_num)

end

theorem degree (G : Shell K next) (i : V) : ∑ j, |K i j| = (Fintype.card M : ℝ) := by
  simpa using G.row i (fun _ => 1)

omit [Fintype M] in
theorem seed_value (G : Shell K next) (v : d.Valid) (ho : Function.Injective o)
    (h : K i j ≠ 0) (hg : 0 < g) (hu : 0 ≤ u) :
    amount d.w (seed o K g u) (dipole i j) = d.y/(3*g/2+u) := by
  have ht := G.edge_ne h
  have hp : 0 < 3*g/2+u := by positivity
  rw [amount,dipole_weight v ht,← vnorm_vac,seed_entry ho G.refl G.noLoop ht,
    vnorm_smul,dipole_norm ho ht,mul_one,abs_mul,abs_neg,abs_inv,abs_of_pos hp,
    G.edge_unit h,mul_one,div_eq_mul_inv d.y]

omit [Fintype M] in
theorem seed_shared (G : Shell K next) (v : d.Valid) (ho : Function.Injective o)
    (h : K i j ≠ 0) (hg : 0 < g) (hu : 0 ≤ u) :
    shared d.w (seed o K g u) i j = d.y/(3*g/2+u) := by
  rw [← joint_total,sum_eq_single (dipole i j)]
  · rw [dipole_l,units_Q,one_mul,G.seed_value v ho h hg hu]
  · intro I hi he
    have hh := seed_pair (g := g) (u := u) ho G.refl G.noLoop
      (joint_iff.mp hi).1 (joint_iff.mp hi).2 (G.edge_ne h) he
    rw [amount,vnorm_zero_iff.mpr hh,mul_zero,mul_zero]
  · simp [joint_iff]

theorem seed_incident (G : Shell K next) (v : d.Valid) (ho : Function.Injective o)
    (hg : 0 < g) (hu : 0 ≤ u) (i : V) :
    incident d.w (seed o K g u) i = Fintype.card M * (d.y/(3*g/2+u)) := by
  let f := fun a => dipole i (next i a)
  have hinj : Function.Injective f := (dipole_inj i).comp (G.simple i)
  rw [incident,← sum_subset (subset_univ (univ.image f))]
  · rw [sum_image hinj.injOn]
    simp only [f,dipole_l,units_Q,one_mul,G.seed_value v ho (G.adj i _) hg hu,
      sum_const,card_univ,nsmul_eq_mul]
  intro I _ hI
  by_cases hi : I i = 0
  · simp [hi]
  have hh : seed o K g u I * block 0 = 0 := by
    by_contra hn
    obtain ⟨j,hj,rfl⟩ := seed_locate ho G.refl G.noLoop hi hn
    obtain ⟨a,rfl⟩ := G.cover i j hj
    exact hI (mem_image.mpr ⟨a,mem_univ _,rfl⟩)
  rw [amount,vnorm_zero_iff.mpr hh,mul_zero,mul_zero]

omit [Fintype M] in
theorem seed_joint (G : Shell K next) (ho : Function.Injective o)
    (h : K i j ≠ 0) (g u : ℝ) :
    twoEnds (seed o K g u) i j * block 0 =
      (-(3*g/2+u)⁻¹ * K i j) • (bond o i j * block 0) := by
  rw [twoEnds,Finset.sum_mul,sum_eq_single (dipole i j)]
  · exact seed_entry ho G.refl G.noLoop (G.edge_ne h) g u
  · exact fun _ hI he => seed_pair ho G.refl G.noLoop (joint_iff.mp hI).1
      (joint_iff.mp hI).2 (G.edge_ne h) he
  · simp [joint_iff]

end Shell

theorem Tariff.Valid.seed_ratio (v : d.Valid) (hg : 3*d.z ≤ g) (hu : 0 ≤ u) :
    d.y/(3*g/2+u) ≤ d.c := by
  have hz := v.z_pos
  have ht : 0 < 3*g/2+u := by linarith
  rw [Tariff.c,div_le_div_iff₀ ht (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hg v.hy.le, mul_nonneg v.hy.le hu]

theorem Shell.seed_one (G : Shell K next) (v : d.Valid) (ho : Function.Injective o)
    (hz : (Fintype.card M:ℝ) = d.z) (hg : 3*d.z ≤ g) (hu : 0 ≤ u)
    (h : K i j ≠ 0) :
    singleEnd d.w (seed o K g u) i j ≤ d.b := by
  have hp : 0 < g := by linarith [v.z_pos]
  have he := shared_split d.w (seed o K g u) i j
  rw [G.seed_shared v ho h hp hu,G.seed_incident v ho hp hu,hz] at he
  unfold Tariff.b
  linarith only [he,mul_le_mul_of_nonneg_left (v.seed_ratio hg hu) (sub_nonneg.mpr v.hz)]

end Kondo
