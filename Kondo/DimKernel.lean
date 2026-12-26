module

public import Kondo.DimVar

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Dimer

open Mirror

variable {V : Type} [Fintype V] {K : V → V → ℝ} {η : V → ℝ} {σ : V → V}
  {a b s w : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

theorem angle (hs : 0 ≤ s) (hu : s ≤ 1) :
    ∃ a b : ℝ, a^2+b^2 = 1 ∧ 2*a*b = s := by
  let p := Real.sqrt (1+s)
  let q := Real.sqrt (1-s)
  have hp : p^2 = 1+s := Real.sq_sqrt (by positivity)
  have hq : q^2 = 1-s := Real.sq_sqrt (by linarith)
  refine ⟨(p+q)/2,(p-q)/2,?_,?_⟩ <;> linarith

theorem identity (hs : ∀ i, η i * η i = 1) (hc : ∀ i, η (σ i) = -η i)
    (hi : Function.Involutive σ) (hl : 0 ≤ s) (hu : s ≤ 1) (K : V → V → ℝ)
    (hw : State ω) (hr : Isotropic ω) :
    (1-s^2)/8 * offMass K + (2*s+s^2)/8 * (∑ i, K (σ i) i) - (3/2)*offMoment K η ω ≤
      ω (rkky K η) - minEnergy (rkky K η) := by
  obtain ⟨a,b,hab,e⟩ := angle hl hu
  obtain ⟨ρ,hρ,hp⟩ := dimer_state hs hc hi hab
  apply le_trans _ (sub_le_sub le_rfl (minEnergy_le _ hρ))
  have hh : (∑ i, K (σ i) i) = ∑ i, ∑ j, if σ i = j then K j i else 0 := by simp
  rw [hh]
  simp only [offMass,offMoment,rkky,map_sum,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply le_of_eq
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  by_cases h : i = j
  · subst j
    rw [spinPair_self,map_smul,map_smul,hw.1,hρ.1]
    simp [moves hs hc i]
  rw [ite_eq_right h,ite_eq_right h,hp i j h,hr.pair,pairWeight,Nat.cast_ofNat]
  rw [← e]
  have hb : η i * η j * (η i * η j) = 1 := by
    rw [mul_mul_mul_comm,hs,hs,one_mul]
  by_cases he : σ i = j
  · rw [ite_eq_left he,ite_eq_left he]
    linear_combination -(K j i * (1/4+a*b)/2)*hb
  rw [ite_eq_right he,ite_eq_right he]
  linear_combination -(K j i * ((1-(2*a*b)^2)/4)/2)*hb

end Dimer

end Kondo
