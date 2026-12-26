module

public import Kondo.ModeFlux

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Readout

variable {V : Type} [Fintype V] {J K U : V → V → ℝ} {η f g v w e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ}

theorem optimize {y r u ε : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r) (hu : 0 ≤ u) (hε : 0 < ε) :
    ∃ a b : ℝ, y*(a*b-(a*b)^2/2) = y*(u-u^2/2) ∧
        a^2/8*r+y*b^2/2 ≤ u*Real.sqrt (y*r)/2 + ε := by
  rcases hy.eq_or_lt with h|h
  · subst y
    exact ⟨0,0,by simp,by simpa using hε.le⟩
  rcases hr.eq_or_lt with hr|hr
  · subst r
    let b := Real.sqrt (2*ε/y)
    have hb : 0 < b := by unfold b; positivity
    refine ⟨u/b,b,by rw [div_mul_cancel₀ _ hb.ne'],?_⟩
    have hh : b^2 = 2*ε/y := Real.sq_sqrt (by positivity)
    rw [hh,mul_zero,mul_zero,Real.sqrt_zero,mul_zero,zero_div,zero_add,zero_add]
    apply le_of_eq
    field_simp
  obtain ⟨a,b,hab,ha,hb⟩ := balance (show 0 < r/4 by positivity) h hu
  refine ⟨a,b,by rw [hab],le_add_of_le_of_nonneg ?_ hε.le⟩
  rw [ha,hb,Real.sqrt_mul h.le,Real.sqrt_div hr.le,show Real.sqrt 4 = 2 by norm_num]
  apply le_of_eq
  have hp := Real.sqrt_pos.mpr hr
  have hq := Real.sqrt_pos.mpr h
  field_simp
  simp only [Real.sq_sqrt hr.le,Real.sq_sqrt h.le]
  ring

theorem Eigen.optimize (h : Eigen K U e) (hk : ∀ i j, K i j = K j i) (hn : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, 0 ≤ K i j * (η i*η j*zz ω i j))
    {δ : ℝ} (ht : ∀ F G : V → V → ℝ,
      ω (gain K η F G) - damage F K η ω - ∑ k, fee K (G k) ≤ δ)
    (u : V → ℝ) (hu : ∀ k, 0 ≤ u k) :
    ∑ k, (e k * (u k - u k^2/2) * mass η ω (U k) -
      u k * Real.sqrt (e k * load K η ω (U k))/2) ≤ δ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let t := ε/((Fintype.card V : ℝ)+1)
  have ht' : 0 < t := by unfold t; positivity
  choose a b hab hcost using fun k =>
    Readout.optimize (h.pos hk hn k) (load_nn hs (U k)) (hu k) ht'
  have hq : (∑ _ : V, t) ≤ ε := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    dsimp only [t]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  apply le_trans _ (add_le_add (h.read hs ht a b) hq)
  rw [← sum_add_distrib]
  exact sum_le_sum fun k _ => by rw [hab k]; linarith only [hcost k]

end Readout

end Kondo
