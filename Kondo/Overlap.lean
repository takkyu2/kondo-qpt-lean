module

public import Kondo.Frame
public import Kondo.Quadratic

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I : Pattern V}
  {A B : Op V} {Y Z : Atom} {η : V → ℝ}


theorem quad_overlap {X Y : Op V} {d : ℝ} (hd : 0 < d)
    (hx : Xᵀ = X) (hy : Yᵀ = Y) (hs : X * X = d • X)
    (he : Y * X * Y * A = Y * A) :
    2 * quad A (X * Y) ≤ quad A X + quad A Y := by
  have h0 := quad_nn A (X * (1-Y))
  rw [transpose_mul,hx,transpose_sub,transpose_one,hy,mul_assoc,← mul_assoc X,
    hs,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul] at h0
  have h1 := nonneg_of_mul_nonneg_right h0 hd
  rw [← mul_assoc,sub_mul,one_mul,mul_sub,mul_one,sub_mul,
    map_sub,map_sub,map_sub,quad_eq he,quad_sym A Y X hy hx] at h1
  linarith

theorem quad_row_sum (s : Finset V) (B : V → Op V) (d : ℝ) (A : Op V)
    (ht : ∀ j ∈ s, (B j)ᵀ = B j) (hs : ∀ j ∈ s, B j * B j = d • B j)
    (hb : ∀ j ∈ s, ∀ k ∈ s, j ≠ k →
      2 * quad A (B j * B k) ≤ quad A (B j) + quad A (B k)) :
    ∑ j ∈ s, quad A (B j) ≤ (d + (s.card:ℝ) - 1) * vacNorm A^2 ∨
      d + (s.card:ℝ) - 1 < 0 := by
  by_cases hneg : d + (s.card:ℝ) - 1 < 0
  · exact Or.inr hneg
  left
  let R := ∑ j ∈ s, B j
  have hx (j : V) (hj : j ∈ s) (k : V) (hk : k ∈ s) :
      2 * quad A (B j * B k) ≤
      quad A (B j) + quad A (B k) + if j = k then (2*d-2) * quad A (B j) else 0 := by
    by_cases he : j = k
    · subst k
      rw [hs j hj,map_smul,smul_eq_mul,ite_eq_left rfl]
      exact le_of_eq (by ring)
    simpa only [he,↓reduceIte,add_zero] using hb j hj k hk he
  have hrow (j : V) (hj : j ∈ s) :
      2 * quad A (B j * R) ≤ ((s.card:ℝ)+2*d-2) * quad A (B j) + quad A R := by
    have he := sum_le_sum (hx j hj)
    simp only [Finset.sum_add_distrib, sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← map_sum, sum_ite_eq, hj,↓reduceIte] at he
    unfold R
    linarith
  have hf := sum_le_sum hrow
  simp only [Finset.sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum,
    ← map_sum,← Finset.sum_mul] at hf
  change 2 * quad A (R * R) ≤ _ * quad A R + _ * quad A R at hf
  have hrt : Rᵀ = R := by unfold R; rw [transpose_sum]; exact sum_congr rfl ht
  have hc := quad_cs A 1 R
  rw [transpose_one,one_mul,one_mul,hrt,quad_one] at hc
  rw [← map_sum]
  change quad A R ≤ _
  by_contra! h
  have hpos : 0 < quad A R := lt_of_le_of_lt
    (mul_nonneg (le_of_not_gt hneg) (sq_nonneg _)) h
  have hl := mul_lt_mul_of_pos_right h hpos
  have hu := mul_le_mul_of_nonneg_left hf (sq_nonneg (vacNorm A))
  linarith

namespace Frame

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (F G : Frame D)

theorem many (s : Finset V) (hn : i ∉ s)
    (ha : ∀ j ∈ s, atSite j G.support * A = A) :
    ∑ j ∈ s, quad A (F.cap G i j) ≤
    ((Fintype.card D : ℝ) + (s.card:ℝ) - 1) * vacNorm A^2 := by
  have he (j : V) (hj : j ∈ s) : i ≠ j := ne_of_mem_of_not_mem hj hn |>.symm
  have hp : (1:ℝ) ≤ Fintype.card D := by exact_mod_cast (show 1 ≤ Fintype.card D from Fintype.card_pos)
  refine (quad_row_sum s (F.cap G i) _ A (fun j hj => F.cap_trans G (he j hj))
    (fun j hj => F.cap_square G (he j hj)) ?_).resolve_right (by linarith [(Nat.cast_nonneg (α := ℝ) s.card)])
  intro j hj k hk hjk
  apply quad_overlap (by linarith : (0:ℝ) < Fintype.card D)
    (F.cap_trans G (he j hj)) (F.cap_trans G (he k hk)) (F.cap_square G (he j hj))
  rw [F.cap_overlap G (he k hk) (he j hj) hjk.symm,mul_assoc,ha j hj]

end Frame

end Kondo
