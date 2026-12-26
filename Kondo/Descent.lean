module

public import Kondo.Ladder

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

variable {e : ℝ} {X Y P N : Panels V} {s a b : Bits V}

theorem cut_diag (o : V → ℕ) (η : V → ℝ) (v : Config V → ℝ) (s a : Bits V) (z : ℝ) :
    wave o η (total V axial *ᵥ v - z • v) s a a =
      ((diagonalSpin s a : ℝ)-z) * wave o η v s a a := by
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,axial_diag,sub_mul]

namespace Floor

variable (F : Floor o J η g u e)
include F

theorem filter_out (h : Dark o J g u e v) (hd : wave o η v s a a ≠ 0)
    (I : Finset (Bits V × Bits V)) :
    ∃ w : Config V → ℝ, Dark o J g u e w ∧ wave o η w s a a ≠ 0 ∧
      ∀ p ∈ I, diagonalSpin p.1 p.2 ≠ diagonalSpin s a → wave o η w p.1 p.2 p.2 = 0 := by
  induction I using Finset.induction_on with
  | empty => exact ⟨v,h,hd,by simp⟩
  | @insert p I _ ih =>
    obtain ⟨w,hw,hn,he⟩ := ih
    by_cases hz : diagonalSpin p.1 p.2 = diagonalSpin s a
    · refine ⟨w,hw,hn,?_⟩
      simpa [hz] using he
    refine ⟨_,hw.cut F.symm (diagonalSpin p.1 p.2),?_,?_⟩
    · rw [cut_diag]
      exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hz)) hn
    intro q hq hneq
    rw [cut_diag]
    rcases mem_insert.mp hq with rfl|hh
    · rw [sub_self,zero_mul]
    rw [he q hh hneq,mul_zero]

theorem integral_spin (h : Dark o J g u e v) (hn : v ≠ 0) :
    ∃ (z : ℤ) (w : Config V → ℝ), Dark o J g u e w ∧ w ≠ 0 ∧
      total V axial *ᵥ w = (z:ℝ) • w := by
  obtain ⟨s,a,hd⟩ := F.diag_nonzero h.eig hn
  obtain ⟨w,hw,ht,he⟩ := F.filter_out h hd univ
  refine ⟨diagonalSpin s a,w,hw,?_,sub_eq_zero.mp (F.detect
    (hw.cut F.symm (diagonalSpin s a)).eig ?_)⟩
  · rintro rfl; simp at ht
  intro t b
  rw [cut_diag]
  by_cases hz : diagonalSpin t b = diagonalSpin s a
  · rw [hz,sub_self,zero_mul]
  rw [he (t,b) (mem_univ _) hz,mul_zero]

theorem down_ladder (hc : ∀ i j, Reach J i j) (h : Dark o J g u e v) (n : ℕ)
    (hz : total V axial *ᵥ v = (n:ℝ) • v) : v = 0 := by
  induction n generalizing v with
  | zero =>
    rw [Nat.cast_zero,zero_smul] at hz
    exact F.centered hc h.eig (mid_of_zero _ _ hz) h.orth
  | succ n ih =>
    have hn : (total V plus)ᵀ *ᵥ v = 0 := by
      apply ih (h.lowered F.symm)
      rw [mulVec_mulVec,axis_lower,sub_mulVec,← mulVec_mulVec,hz,mulVec_smul,
        Nat.cast_succ,add_smul,one_smul,add_sub_cancel_right]
    have hl := ladder_identity hz
    rw [hn,zero_dotProduct] at hl
    by_contra he
    have hh := mul_pos (show (0:ℝ) < 2*((n.succ:ℕ):ℝ) by positivity) (self_pos he)
    linarith only [hh,hl,show 0 ≤ (total V plus *ᵥ v) ⬝ᵥ (total V plus *ᵥ v)
      from sum_nonneg (fun _ _ => mul_self_nonneg _)]

theorem up_ladder (hc : ∀ i j, Reach J i j) (h : Dark o J g u e v) (n : ℕ)
    (hz : total V axial *ᵥ v = -(n:ℝ) • v) : v = 0 := by
  induction n generalizing v with
  | zero =>
    rw [Nat.cast_zero,neg_zero,zero_smul] at hz
    exact F.centered hc h.eig (mid_of_zero _ _ hz) h.orth
  | succ n ih =>
    have hn : total V plus *ᵥ v = 0 := by
      apply ih h.raised
      rw [mulVec_mulVec,sub_eq_iff_eq_add.mp (axis_total V),add_mulVec,← mulVec_mulVec,
        hz,mulVec_smul,Nat.cast_succ]
      module
    have hl := ladder_identity hz
    rw [hn,zero_dotProduct] at hl
    by_contra he
    have hh := mul_pos (show (0:ℝ) < 2*((n.succ:ℕ):ℝ) by positivity) (self_pos he)
    linarith only [hh,hl,show 0 ≤ ((total V plus)ᵀ *ᵥ v) ⬝ᵥ ((total V plus)ᵀ *ᵥ v)
      from sum_nonneg (fun _ _ => mul_self_nonneg _)]

theorem unique (hc : ∀ i j, Reach J i j) (h : Dark o J g u e v) : v = 0 := by
  by_contra hn
  obtain ⟨z,w,hw,hn',hz⟩ := F.integral_spin h hn
  apply hn'
  cases z with
  | ofNat n => exact F.down_ladder hc hw n (by simpa using hz)
  | negSucc n => exact F.up_ladder hc hw (n+1) (by simpa using hz)

theorem singlet (hc : ∀ i j, Reach J i j) (hv : H o J g u *ᵥ v = e • v) :
    SpinZero v := by
  apply spin_from_pm
  · apply F.unique hc
    constructor
    · rw [mulVec_mulVec,← plus_H,← mulVec_mulVec,hv,mulVec_smul]
    · rw [dotProduct_mulVec,← mulVec_transpose,minus_vacuum,zero_dotProduct]
  apply F.unique hc
  constructor
  · rw [mulVec_mulVec,← minus_H o J g u F.symm,← mulVec_mulVec,hv,mulVec_smul]
  · rw [dotProduct_mulVec,← mulVec_transpose,transpose_transpose,plus_vacuum,zero_dotProduct]

end Floor

end Fold
end Kondo
