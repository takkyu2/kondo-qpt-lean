module

public import Kondo.PulseComm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology Set Metric NormedSpace
open scoped Matrix Kronecker

namespace Kondo

namespace Pulse

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E] [NormedAlgebra ℚ E]

theorem evolve_deriv {D F B : E} (hc : D * F - F * D = B) (hb : Commute D B)
    (P : E) {t ε : ℝ} (ht : t + ε ≠ 0) :
    HasDerivAt (fun x : ℝ => exp ((-(x+ε)⁻¹) • D)*exp (x • F)*P)
      ((F - (t+ε)⁻¹ • B + ((t+ε)⁻¹)^2 • D) *
        (exp ((-(t+ε)⁻¹) • D)*exp (t • F)*P)) t := by
  let u := fun x : ℝ => -(x+ε)⁻¹
  have hu : HasDerivAt u (((t+ε)⁻¹)^2) t := by
    simpa only [neg_div,neg_neg,one_div,inv_pow] using!
      (((hasDerivAt_id' t).add_const ε).inv ht).neg
  have hd := (hasDerivAt_exp_smul_const' D (u t)).scomp t hu
  have hh := (hd.mul (hasDerivAt_exp_smul_const' F t)).mul_const P
  simp only [Function.comp_apply,Pi.mul_apply] at hh
  rw [← mul_assoc (exp _) F, pull hc hb] at hh
  simp only [u,neg_smul,add_mul,sub_mul,mul_assoc,
    smul_mul_assoc,neg_mul] at hh ⊢
  convert hh using 1
  abel

theorem extract_eps [ProperSpace E] {C : Set E} {D F B P : E} {b ε : ℝ}
    (hc : D * F - F * D = B) (hb : Commute D B) (hp : D*P = 0)
    (ht : 0 ≤ b) (he : 0 < ε) (hcl : IsClosed C) (hi : P ∈ C)
    (hm : ∀ x s : ℝ, 0 ≤ s → ∀ y ∈ C, exp (s • (F - x • B + x^2 • D))*y ∈ C) :
    exp ((-(b+ε)⁻¹) • D)*exp (b • F)*P ∈ C := by
  have ha : ContinuousOn (fun x => (x+ε)⁻¹) (Set.Icc 0 b) :=
    (continuousOn_id.add continuousOn_const).inv₀ (fun x hx => (add_pos_of_nonneg_of_pos hx.1 he).ne')
  apply evolution (A := fun t => F - (t+ε)⁻¹ • B + ((t+ε)⁻¹)^2 • D)
    (f := fun x : ℝ => exp ((-(x+ε)⁻¹) • D)*exp (x • F)*P) ht hcl
  · rwa [zero_smul,exp_zero,mul_one,fixed hp]
  · exact (continuousOn_const.sub (ha.smul continuousOn_const)).add
      ((ha.pow 2).smul continuousOn_const)
  · exact fun _ hx => evolve_deriv hc hb _ (add_pos_of_nonneg_of_pos hx.1 he).ne'
  · exact fun _ _ => hm _

theorem extract [ProperSpace E] {C : Set E} {D F B P : E} {b : ℝ}
    (hc : D * F - F * D = B) (hb : Commute D B) (hp : D*P = 0)
    (ht : 0 < b) (hcl : IsClosed C) (hi : P ∈ C)
    (hm : ∀ x s : ℝ, 0 ≤ s → ∀ y ∈ C, exp (s • (F - x • B + x^2 • D))*y ∈ C) :
    ∃ R ∈ C, exp (b • F)*P = exp (b⁻¹ • D) * R := by
  refine ⟨exp ((-b⁻¹) • D)*exp (b • F)*P,?_,?_⟩
  · have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h1 : Tendsto (fun ε => b + ε) (𝓝[>] 0) (𝓝 b) := by
      simpa only [add_zero] using! (tendsto_const_nhds (x := b)).add h0
    apply hcl.mem_of_tendsto (f := fun ε => exp ((-(b+ε)⁻¹) • D)*exp (b • F)*P)
      (b := 𝓝[>] (0:ℝ))
    · exact ((exp_continuous.continuousAt.tendsto.comp
        ((h1.inv₀ ht.ne').neg.smul tendsto_const_nhds)).mul
          tendsto_const_nhds).mul tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact extract_eps hc hb hp ht.le hε hcl hi hm
  · rw [neg_smul,← mul_assoc,← mul_assoc,cancel,one_mul]

end Pulse

end Kondo
