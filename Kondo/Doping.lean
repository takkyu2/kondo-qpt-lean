module

public import Kondo.Coarse

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {A : Op V} {v : Config V → ℝ} {q t : ℝ}

def net (x : Config V) : ℝ := ∑ i, charge (x i) (x i)

theorem charge_offdiag {a b : Orb} (h : a ≠ b) : charge a b = 0 := by
  have he (i : Orb) : E i i a b = 0 := by
    by_cases hi : i = a
    · subst i; simp [E,h]
    simp [E,hi]
  simp [charge,he]

theorem charge_diagonal (V : Type) [Fintype V] : totalQ V = diagonal net := by
  ext x y
  rw [totalQ, Matrix.sum_apply,diagonal_apply]
  by_cases h : x = y
  · simp [h,net,atSite]
  rw [ite_eq_right h]
  apply sum_eq_zero
  intro i _
  simp only [atSite,of_apply]
  split
  next ht =>
    apply charge_offdiag
    intro he
    rw [← he, Function.update_eq_self] at ht
    exact h ht
  rfl

theorem net_off (hc : totalQ V * A = A * totalQ V) (x y : Config V)
    (h : net x ≠ net y) : A x y = 0 := by
  rw [charge_diagonal] at hc
  have he := congrArg (fun B : Op V => B x y) hc
  simp only [diagonal_mul,mul_diagonal] at he
  have hz : (net x - net y)*A x y = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)

theorem eigen_sector (hc : totalQ V * A = A * totalQ V)
    (hv : v ≠ 0) (he : A *ᵥ v = t • v) :
    ∃ (q : ℝ) (ω : Op V →ₗ[ℝ] ℝ), Sector ω q ∧ ω A = t := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hv
  let w (y : Config V) := if net y = net x then v y else 0
  have hw : w ≠ 0 := by
    intro h
    exact hx (by simpa [w] using congrFun h x)
  have hq : totalQ V *ᵥ w = net x • w := by
    rw [charge_diagonal]
    funext y
    rw [diagonal_action]
    by_cases hy : net y = net x <;> simp [w,hy]
  have ht : A *ᵥ w = t • w := by
    funext y
    have hs : (A *ᵥ w) y = if net y = net x then (A *ᵥ v) y else 0 := by
      by_cases hy : net y = net x
      · rw [ite_eq_left hy]
        refine sum_congr rfl fun z _ => ?_
        by_cases hz : net z = net x
        · simp [w,hz]
        simp [net_off hc y z (by rw [hy]; exact Ne.symm hz)]
      rw [ite_eq_right hy]
      apply sum_eq_zero
      intro z _
      by_cases hz : net z = net x
      · simp [net_off hc y z (by rw [hz]; exact hy)]
      simp [w,hz]
    rw [hs,he]
    by_cases hy : net y = net x <;> simp [w,hy]
  refine ⟨net x,expect w,expect_sector hw hq,?_⟩
  rw [expect_apply,ht,dotProduct_smul,smul_eq_mul,mul_div_cancel_right₀ _ (self_pos hw).ne']

theorem sector_config (x : Config V) :
    ∃ ω : Op V →ₗ[ℝ] ℝ, Sector ω (net x) := by
  let v (y : Config V) : ℝ := if x = y then 1 else 0
  have hn : v ≠ 0 := by intro h; have := congrFun h x; simp [v] at this
  refine ⟨expect v,expect_sector hn ?_⟩
  rw [charge_diagonal]
  funext y
  rw [diagonal_action]
  by_cases h : x = y <;> simp [v,h]

theorem net_subset (s : Finset V) (b : Orb) :
    net (fun i => if i ∈ s then b else 0) = (s.card:ℝ)*charge b b := by
  have hz : charge 0 0 = 0 := by norm_num [charge,E,Matrix.single_apply]
  have he (i : V) : charge (if i ∈ s then b else 0) (if i ∈ s then b else 0) =
      if i ∈ s then charge b b else 0 := by split <;> simp [hz]
  simp only [net,he,← Finset.sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]

theorem sectors_exist (V : Type) [Fintype V] (k : ℕ) (hk : k ≤ Fintype.card V) :
    (∃ ω : Op V →ₗ[ℝ] ℝ, Sector ω (k:ℝ)) ∧
    (∃ ω : Op V →ₗ[ℝ] ℝ, Sector ω (-(k:ℝ))) := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (n := k) (s := (univ : Finset V)) (by simpa using hk)
  have hp := sector_config (fun i => if i ∈ s then (6:Orb) else 0)
  have hm := sector_config (fun i => if i ∈ s then (4:Orb) else 0)
  rw [net_subset,hs] at hp hm
  have h1 : charge 6 6 = 1 := by norm_num [charge,E,Matrix.single_apply]
  have h2 : charge 4 4 = -1 := by norm_num [charge,E,Matrix.single_apply]
  simpa only [h1,h2,mul_one,mul_neg] using And.intro hp hm

end Kondo
