module

public import Kondo.Descent
public import Kondo.Simple

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

variable {e : ℝ} {X Y P N : Panels V} {s a b : Bits V}

theorem max_charge {ρ : Op V →ₗ[ℝ] ℝ} {q : ℝ} (h : Sector ρ q) :
    |q| ≤ Fintype.card V := by
  obtain ⟨I,hI⟩ : ∃ I, 0 < ρ (block I) := by
    by_contra! he
    have hh := sum_nonpos (s := univ) (fun I _ => he I)
    rw [h.1.block_sum] at hh
    norm_num at hh
  exact (sector_support h I hI).trans (by exact_mod_cast card_le_univ (modes I 2))

theorem charged_no_ground {ρ : Op V →ₗ[ℝ] ℝ} {q : ℝ} (h : Sector ρ q)
    (hq : q ≠ 0) (hv : totalQ V *ᵥ v = 0) : ρ (vecMulVec v v) = 0 := by
  have ht := h.2 (vecMulVec v v)
  rw [mul_vecMulVec,hv,zero_vecMulVec,map_zero] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left hq

namespace Floor

variable (F : Floor o J η g u e)
include F

theorem away (hc : ∀ i j, Reach J i j) :
    ∃ a : ℝ, e < a ∧ Away (H o J g u) (vacuum V) a := by
  obtain ⟨a,w,hw,he,hl⟩ := min_eigen
    (H o J g u + vecMulVec (vacuum V) (vacuum V))
    (by rw [transpose_add,H_trans o J g u F.symm,transpose_vecMulVec])
  refine ⟨a,?_,?_⟩
  · have hb := F.below _ (expect_state (unit_nonzero hw))
    rw [expect_apply,hw,div_one] at hb
    rw [add_mulVec,outer_apply] at he
    have hd := congrArg (fun x => w ⬝ᵥ x) he
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hw,smul_eq_mul,smul_eq_mul,
      mul_one,dotProduct_comm w (vacuum V)] at hd
    by_contra! hh
    have hz : vacuum V ⬝ᵥ w = 0 := by nlinarith [sq_nonneg (vacuum V ⬝ᵥ w)]
    have hae : a = e := by rw [hz] at hd; linarith
    rw [hz,zero_smul,add_zero,hae] at he
    exact unit_nonzero hw (F.unique hc ⟨he,hz⟩)
  intro x hx
  by_cases he : x = 0
  · simp [he]
  have hp := hl _ (expect_state he)
  rw [expect_apply,add_mulVec,outer_apply,hx,zero_smul,add_zero] at hp
  exact (le_div_iff₀ (self_pos he)).mp hp

theorem separation (hc : ∀ i j, Reach J i j) (hv : v ⬝ᵥ v = 1)
    (he : H o J g u *ᵥ v = e • v) : ∃ d, Insulator (H o J g u) d 0 := by
  obtain ⟨a,ha,hg⟩ := F.away hc
  have ht := H_trans o J g u F.symm
  have hs := hg.transfer ht ha he hv
  have hq := F.half he
  have hgr : Ground (H o J g u) (expect v) :=
    ⟨expect_half (unit_nonzero hv) hq, fun ρ h => (expect_eigen hv he).le.trans (F.below ρ h.1)⟩
  let n := (Fintype.card V:ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let d := (a-e)/(n+1)
  have hd : 0 < d := div_pos (sub_pos.mpr ha) (by positivity)
  have hm : d*(n+1) = a-e := div_mul_cancel₀ _ (by positivity)
  have hle : d ≤ a-e := by nlinarith
  refine ⟨d,hd,e,v,hv,he,hq,F.singlet hc he,hgr,?_,?_,?_,?_⟩
  · intro ρ h
    have hh := h.2 _ hgr.1
    rw [expect_eigen hv he] at hh
    apply h.1.1.pure hv
    apply le_antisymm (h.1.1.rank_le hv)
    by_contra! hf
    linarith only [hh,hs.state_bound ht he hv h.1.1,mul_pos (sub_pos.mpr ha) (sub_pos.mpr hf)]
  · intro ρ h
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by linarith : 3*d/4 ≤ a-e) (sub_nonneg.mpr (h.rank_le hv)))) (hs.state_bound ht he hv h)
  · intro ρ h
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle
      (sub_nonneg.mpr (h.1.rank_le hv)))) (hs.state_bound ht he hv h.1)
  · intro q hq' ρ h
    have hh := hs.state_bound ht he hv h.1
    rw [charged_no_ground h hq' hq,sub_zero,mul_one] at hh
    have hx : |q| ≤ n := max_charge h
    nlinarith [mul_nonneg hd.le (abs_nonneg q)]

end Floor

end Fold
end Kondo
