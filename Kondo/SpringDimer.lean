module

public import Kondo.RadialData
public import Kondo.DimResult

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Spring

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


open Dimer
variable {L : ℕ} {g : ℝ} {ω : Op (Honey L) →ₗ[ℝ] ℝ}

theorem c_bound (hg : 0 < g) (ht : g ≤ 1/2^22) (hd : Size L (g/20))
    (hw : Ground (H (ordering _) (honeyJ L) g 0) ω) :
    0.08535 ≤ Infra.moment (freeK (honeyJ L) (g/20)) honeyColor ω := by
  let K := freeK (honeyJ L) (g/20)
  let N := (Fintype.card (Honey L) : ℝ)
  have hn : 0 < N := by unfold N; positivity
  obtain ⟨hD,hD'⟩ := (Radial.parameters hd).2.2.2.2.2
  have hv : 80000 ≤ ((L:ℝ)+3)*g := by linarith only [hd.large]
  have hr := ground_rotation (ordering_injective _) honey_symm (honey_bip L)
    honey_connected hg le_rfl hw
  have hl : 0.13278*N ≤ offMass K := (le_div_iff₀ hn).mp hD
  have hu : offMass K ≤ 0.1342*N := (div_le_iff₀ hn).mp hD'
  have hm : 0.145*offMass K ≤ ∑ x, K (honeyStep x 0) x := by
    have hh := match_sum (K := K) (σ := fun x => honeyStep x 0) (fun x => hd.edge_low x 0)
    change N*0.01949 ≤ _ at hh
    linarith only [hh,hn,hu]
  have hp := dimer_lower K honeyColor (fun x => honeyStep x 0) (honey_bip L).1
    (fun x => honey_bipartite x 0) (fun x => honey_mirror x 0) 0.145
    (by norm_num) (by norm_num) hm ω hw.1.1 hr
  have hc : ω (rkky K honeyColor)-minEnergy (rkky K honeyColor) ≤
      0.05328*N*exchangeErrorScale g := ((honey_rkky L g hg ht hv).2.1 ω hw).1
  have hz := (DOS.small hg ht).error_le
  have h0 : 0 < Infra.count K := lt_of_lt_of_le (by norm_num : (0:ℝ)<0.13278) hD
  change 0.08535 ≤ offMoment K honeyColor ω/N/Infra.count K
  rw [le_div_iff₀ h0,Infra.count,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hn.le
  linarith only [hp,hc,hl,hn,mul_le_mul_of_nonneg_left hz hn.le]

end Spring

end Kondo
