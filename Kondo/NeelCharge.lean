module

public import Kondo.GullSum
public import Kondo.NeelLine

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

theorem extract (hm : Modal K η ω (Fintype.card V*δ)) (he : Eigen K U e)
    (hp : 0 < D) (hc : 0 < C) (hn : 0 < (Fintype.card V:ℝ))
    (hD : Infra.count K = D) (hC : Infra.moment K η ω = C)
    (ht : Shoal.Estimates (fun i => 1-e i/D) (Shoal.ratio K η ω U) τ)
    (hz : ∀ i, Gull.Zone (e i/D) (τ i)) :
    (C+0.075)/1.3-√C*0.31231-δ/(0.00225*D) ≤
      (∑ i, Gull.bottom (e i/D)*Readout.mass η ω (U i))/Fintype.card V := by
  have hi := hm.2 U e he
  dsimp only at hi
  simp only [Nat.cast_ofNat] at hi
  obtain ⟨hs,h1,h2,_,h3,_⟩ := hi
  rw [Infra.moment,hD,div_eq_iff hp.ne'] at hC
  unfold Infra.count at hD
  rw [hD,(div_eq_iff hn.ne').mp hC] at h2
  have hb := share_sum hp h1 h2
  have hr (i : V) : 0 ≤ Shoal.ratio K η ω U i ∧ Shoal.ratio K η ω U i ≤ 1 := by
    obtain ⟨_,_,ha,hb⟩ := hs i
    rw [hC] at hb
    rw [Shoal.ratio,hC]
    exact ⟨by positivity,(div_le_one (by positivity)).mpr hb⟩
  have ha := Gull.average ht hz hr
  have hw (i : V) : Readout.load K η ω (U i) ≤ 4*(D*(C*Shoal.ratio K η ω U i)) := by
    rw [Shoal.ratio,hC]
    field_simp
    exact le_rfl
  have hl := sum_le_sum (s := univ) fun i _ => shift_line hp (hs i).1 (hs i).2.1 hc.le
    (hr i).1 (hw i)
  rw [← Finset.mul_sum,hb,sum_add_distrib,← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum] at hl
  have hu := mul_le_mul_of_nonneg_left ha (show 0 ≤ 0.00225*D*√C by positivity)
  norm_num at hl hu ⊢
  field_simp
  linarith only [hl,h3,hu]

end Neel

end Kondo
