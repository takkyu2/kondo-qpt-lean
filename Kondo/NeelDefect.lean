module

public import Kondo.NeelLow
public import Kondo.JointPass

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Neel

open Real DOS Reverse Readout Diffusion Trinomial

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {e τ η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {C D A N L' P b y m r v a u d g δ ε : ℝ} {L : ℕ}

open Infra Radial
variable {U : Honey L → Honey L → ℝ} {e τ : Honey L → ℝ}
  {ω : Op (Honey L) →ₗ[ℝ] ℝ}

theorem low_bound (h : Size L d) (he : Joint.Bands (freeK (honeyJ L) d) (walk L) U e τ)
    (i : Honey L) :
    let K := freeK (honeyJ L) d
    Gull.bottom (e i/Infra.count K) ≤ (1-e i/value K)^2*τ i^54000+0.000135 := by
  obtain ⟨hr,ha,_,_,_,hd,hd'⟩ := parameters h
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ)<0.13278) hd
  have hb := bump (laws h he i) (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.3)
    hp.le) hr.pos.le) ((div_le_one hr.pos).mpr (by linarith only [ha,hd']))
  have hx : (1.3*Infra.count (freeK (honeyJ L) d)/value (freeK (honeyJ L) d))*
      (e i/Infra.count (freeK (honeyJ L) d)/1.3) = e i/value (freeK (honeyJ L) d) := by
    have := hr.pos
    field_simp
  rw [hx] at hb
  exact hb

theorem bottom_le (h : Size L d) (he : Joint.Bands (freeK (honeyJ L) d) (walk L) U e τ)
    (hw : State ω) :
    let K := freeK (honeyJ L) d
    (∑ i, Gull.bottom (e i/Infra.count K)*Readout.mass honeyColor ω (U i))/Fintype.card (Honey L) ≤
      corr (walk L) K honeyColor ω 54000 + 0.000135/4 := by
  have ht (i : Honey L) := low_bound h he i
  dsimp only at ht ⊢
  rw [Joint.lifted (parameters h).1 he hw]
  have hh := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_right (ht i) (Readout.mass_nn hw honeyColor (U i))
  simp only [add_mul,sum_add_distrib,← Finset.mul_sum,he.1.parseval hw (honey_bip L).1] at hh
  field_simp
  linarith only [hh]

end Neel

end Kondo
