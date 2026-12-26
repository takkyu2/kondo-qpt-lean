module

public import Kondo.SeedCost

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}
  {C D E : Table V} {η : V → ℝ}

variable {K : V → V → ℝ} {g u : ℝ} {M : Type} [Fintype M] {next : V → M → V}


theorem trip_inner (h : i ≠ j) :
    (tripVector i j)ᵀ * tripVector i j = (3:ℝ) • (P i * P j) := by
  rw [trip_expand,transpose_add,transpose_add,transpose_neg]
  simp +decide [duo_trans h,unit_trans,neg_mul,mul_neg,add_mul,mul_add,
    duo_mul h,unit_mul,P,show duo i j singlet singlet = atSite i singlet * atSite j singlet from rfl]
  module

theorem trip_size (h : i ≠ j) : vacNorm (tripVector i j) ≤ rt := by
  apply le_of_sq_le_sq _ rt_pos.le
  rw [vnorm_sq,trip_inner h,map_smul,smul_eq_mul,← eval_right (P i * P j),mul_assoc]
  simpa using rt_sq

theorem trip_returns (ho : Function.Injective o) (h : i ≠ j) :
    bond o i j * (bond o i j * block 0) = block 0 + tripVector i j * block 0 := by
  have he := congrArg (fun A => A * block 0) (bond_square_PP ho h)
  simpa only [add_mul,mul_assoc,P_block,Pi.zero_apply,↓reduceIte] using he

theorem trip_at (h : i ≠ j) :
    T i * tripVector i j = tripVector i j ∧ T j * tripVector i j = tripVector i j := by
  constructor
  · calc
      _ = T i * (T i * T j * tripVector i j) := by rw [trip_kept h]
      _ = _ := by rw [← mul_assoc,← mul_assoc,T_sq,trip_kept h]
  · calc
      _ = T j * (T i * T j * tripVector i j) := by rw [trip_kept h]
      _ = _ := by rw [← mul_assoc,← mul_assoc,keep_mul (T_comm h.symm) (T_sq j),T_comm h.symm,trip_kept h]

theorem trip_far (ho : Function.Injective o) (h : i ≠ j) :
    Periphery i j 0 (tripVector i j * block 0) := by
  intro k hi hj
  have he : bond o i j * bond o i j * P k = P k * (bond o i j * bond o i j) :=
    ((inside_bond ho i j).mul (inside_bond ho i j)) k
      (by simp [hi,hj]) _ _ (even_graded evenP)
  have ht := trip_returns ho h
  rw [← mul_assoc] at ht
  rw [Pi.zero_apply,partAt_zero,eq_sub_of_add_eq' ht.symm,mul_sub,← mul_assoc,
    ← he,mul_assoc]
  simp only [P_block,Pi.zero_apply,↓reduceIte]

theorem remote_empty (d : Tariff) (i j : V) : d.remote 0 i j = 1 := by
  simp [Tariff.remote,rate]

theorem pay_trip (ho : Function.Injective o) (h : i ≠ j)
    (_v : d.Valid) (hf : Cover d i j F (usual d s)) :
    gaugeSum d.w (F * (tripVector i j * block 0)) ≤ rt*d.x^2 := by
  obtain ⟨hi,hj⟩ := trip_at h
  have ht := hf.pay h (trip_far ho h) (a := 1) (b := 1)
    (by rw [partAt_one,← mul_assoc,hi]) (by rw [partAt_one,← mul_assoc,hj])
  apply ht.trans
  simp only [remote_empty,usual,Bill.fee,show (1:Tag) ≠ 0 from by decide,
    ↓reduceIte,Tariff.edge,rate,one_mul,eq_self,vnorm_vac]
  rw [← sq,mul_comm rt]
  exact mul_le_mul_of_nonneg_left (trip_size h) (sq_nonneg _)

end Kondo
