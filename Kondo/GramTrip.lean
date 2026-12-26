module

public import Kondo.RankPair

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I : Pattern V}
  {A B : Op V} {Y Z : Atom} {η : V → ℝ}


theorem lift_projector {Z X : Op V} (hx : X * (Zᵀ * Z) * X = X) :
    Z * X * Zᵀ * (Z * X * Zᵀ) = Z * X * Zᵀ := by
  rw [← mul_assoc,← mul_assoc,mul_assoc _ Zᵀ Z,mul_assoc Z X,
    mul_assoc Z (X * (Zᵀ * Z)),hx]

theorem split_gram {Z R D : Op V} (hrt : Rᵀ = R) (hrs : R * R = R)
    (hdt : Dᵀ = D) (hds : D * D = D) (hd : D * R = D) (hr : R * D = D)
    (hz : Z * R = Z) (hs : Zᵀ * Z = (2:ℝ) • R + D) (A : Op V) :
    quad A (Z * Zᵀ) ≤ 2 * vacNorm A^2 + quad A (Z * D * Zᵀ) / 3 := by
  let X := (1/2 : ℝ) • R - (1/6 : ℝ) • D
  have ht : (Z * X * Zᵀ)ᵀ = Z * X * Zᵀ := by
    simp [X,hrt,hdt,mul_assoc]
  have he : X * (Zᵀ * Z) * X = X := by
    rw [hs]
    unfold X
    simp only [mul_sub,sub_mul,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,hd,hr,hrs,hds]
    module
  have hb := (quad_bounds A ht (lift_projector he)).2
  unfold X at hb
  rw [mul_sub,mul_smul_comm,mul_smul_comm,hz,sub_mul,smul_mul_assoc,
    smul_mul_assoc,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hb
  linarith

theorem trip_kept (h : i ≠ j) : T i * T j * tripVector i j = tripVector i j := by
  rw [← partAt_one,← partAt_one,trip_expand]
  change duo i j (part 1) (part 1) * _ = _
  simp +decide [mul_add,duo_mul h,part_unit]

theorem tt_pp (h : i ≠ j) : T i * T j * (P i * P j) = 0 := by
  rw [← mul_assoc,mul_assoc _ (T j)]
  have he : T j * P i = P i * T j := by
    rw [← partAt_one]
    exact disjoint_sites h.symm _ _
  rw [he,← mul_assoc,TP,zero_mul,zero_mul]

theorem trip_amp (ho : Function.Injective o) (h : i ≠ j) :
    T i * T j * bond o i j * bond o i j * (P i * P j) = tripVector i j := by
  rw [mul_assoc _ (bond o i j) (bond o i j),mul_assoc,bond_square_PP ho h,
    mul_add,tt_pp h,zero_add,trip_kept h]

theorem trip_density (ho : Function.Injective o) (h : i ≠ j) :
    T i * T j * bond o i j * backProj o i j * (T i * T j * bond o i j)ᵀ =
      tripCap i j := by
  have hm (X E B : Op V) (ht : Eᵀ = E) (hs : E * E = E) (hb : Bᵀ = B) :
      X * (B * E * B) * Xᵀ = X * B * E * (X * B * E)ᵀ := by
    rw [transpose_mul,ht,transpose_mul,hb,← mul_assoc _ E (B * Xᵀ),
      mul_assoc _ E E,hs]
    simp only [mul_assoc]
  rw [backProj,hm _ _ _ (pp_trans h) (pp_sq h) (bond_trans _ _ _),
    trip_amp ho h,trip_outer h]

theorem tt_dominated (ho : Function.Injective o) (h : i ≠ j)
    (ht : T i * T j * A = A) :
    vacNorm (bond o i j * A)^2 ≤ 2 * vacNorm A^2 + quad A (tripCap i j) / 3 := by
  let Z := T i * T j * bond o i j
  have hzt : Zᵀ = bond o i j * (T i * T j) := by
    rw [show Z = T i * T j * bond o i j from rfl,transpose_mul,tt_trans h,bond_trans]
  have hs : Zᵀ * Z = (2:ℝ) • etaProj i j + backProj o i j := by
    rw [hzt,show Z = T i * T j * bond o i j from rfl, ← mul_assoc,
      mul_assoc _ (T i * T j) (T i * T j),tt_sq h,TT_gram ho h]
  have he := split_gram (eta_trans h) (eta_sq h) (back_trans o h) (back_square ho h)
    (back_eta ho h) (eta_back ho h) (SS_image ho h (TT_SS h)) hs A
  rw [trip_density ho h] at he
  have hp : quad A (Z * Zᵀ) = vacNorm (bond o i j * A)^2 := by
    have hw := quad_sq A Zᵀ
    rw [transpose_transpose] at hw
    rw [hw,hzt,mul_assoc,ht]
  rw [← hp]
  exact he

theorem tt_trivial (ho : Function.Injective o) (h : i ≠ j)
    (ht : T i * T j * A = A) :
    vacNorm (bond o i j * A)^2 ≤ 3 * vacNorm A^2 := by
  have hct : (tripCap i j)ᵀ = tripCap i j := spinFrame.cap_trans dualFrame h
  have hcs : tripCap i j * tripCap i j = (3:ℝ) • tripCap i j := by
    simpa [tripCap] using spinFrame.cap_square dualFrame h
  have he := quad_nn A ((3:ℝ) • 1 - tripCap i j)
  simp only [transpose_sub,transpose_smul,hct,transpose_one,mul_sub,sub_mul,
    smul_mul_assoc,mul_smul_comm,hcs,mul_one,one_mul,map_sub,map_smul,smul_eq_mul,quad_one] at he
  linarith [tt_dominated ho h ht]

end Kondo
