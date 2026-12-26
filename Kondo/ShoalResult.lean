module

public import Kondo.ShoalCenter
public import Kondo.ShoalRatio
public import Kondo.PathLaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Shoal

open Real DOS Readout Diffusion Trinomial

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {T B : Matrix V V ℝ}
  {e τ f η : V → ℝ} {ω : Op V →ₗ[ℝ] ℝ} {b c a h d D C L' : ℝ}
  {L n m : ℕ}

open Reverse
variable {U : Honey L → Honey L → ℝ} {e τ : Honey L → ℝ} {ω : Op (Honey L) →ₗ[ℝ] ℝ}
  {g : ℝ}

theorem estimates (hd : Size L d) (hg : 0 < g)
    (hw : Ground (H (ordering _) (honeyJ L) g 0) ω)
    (he : Joint.Bands (freeK (honeyJ L) d) (walk L) U e τ)
    (hc : 0 < offMoment (freeK (honeyJ L) d) honeyColor ω) :
    Estimates (fun k => val (e k) (Infra.count (freeK (honeyJ L) d)))
      (ratio (freeK (honeyJ L) d) honeyColor ω U) τ := by
  have hr := (Radial.parameters hd).1
  have hk := Radial.degree (L := L) hd.pos
  have hD := count_pos hd
  have hp := (honey_bip L).1
  have hz (i j : Honey L) : 0 ≤ freeK (honeyJ L) d i j*(honeyColor i*honeyColor j*zz ω i j) :=
    mul_nonneg (hr.nn i j) (((honey_finite L g 0 hg le_rfl).2 ω hw).2 i j).1.le
  have hm := convert_weight (by positivity) hc (weighted_val he.1 hD hk hr.nn hr.sym hp hz
    (fun i => (Axis.uniform hd i).2))
  rw [show (0.148:ℝ)/2=0.074 by norm_num] at hm
  refine ⟨range_bound he.1 hD hk hr.nn,val_trace he.1 hD hk,
    val_sq he.1 hD hk hr.sym (fun i => (Axis.uniform hd i).1),third_moment hd he.1,
    ratio_trace he.1 hc hr.sym hp (by positivity),hm,?_⟩
  intro n hn hu
  have hb := hd.box
  exact ratio_price he (honey_graph L) hr.sym hz (by positivity) hc hn (honey_return (by omega))

end Shoal

end Kondo
