module

public import Kondo.WaveLine
public import Kondo.WaveLow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Infra

open Readout Real

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {η e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {D N C δ q d m r x y z : ℝ}

theorem total (h : Modal K η ω δ) (he : Eigen K U e)
    (hN : (Fintype.card V:ℝ) = N) (hD : offMass K/N = D)
    (hC : offMoment K η ω/N = D*C) (hp : 0 < D) (hc : 0 ≤ C) (hq : 0 < q) :
    q * offMoment K η ω ≤ δ + q*D*((∑ i, low q (e i/D)*Readout.mass η ω (U i)) +
      √C*∑ i, bill q (e i/D)) := by
  have hh := h.2 U e he
  dsimp only at hh
  rw [hN,hD,hC] at hh
  simp only [Nat.cast_ofNat] at hh
  obtain ⟨hs,_,hm,_,ht,_⟩ := hh
  have hw := sum_le_sum (s := univ) fun i _ => line hp hq (hs i).1 (hs i).2.1 hc (hs i).2.2.2
  rw [← Finset.mul_sum,hm,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_add_distrib,← Finset.mul_sum] at hw
  exact hw.trans (add_le_add_left ht _)

theorem normalized (h : Modal K η ω (N*δ)) (he : Eigen K U e)
    (hN : (Fintype.card V:ℝ) = N) (hD : offMass K/N = D)
    (hC : offMoment K η ω/N = D*C)
    (hn : 0 < N) (hp : 0 < D) (hc : 0 ≤ C) (hq : 0 < q) :
    C - √C*((∑ i, bill q (e i/D))/N) - δ/(q*D) ≤
      (∑ i, low q (e i/D)*Readout.mass η ω (U i))/N := by
  have ht := total h he hN hD hC hp hc hq
  rw [(div_eq_iff hn.ne').mp hC] at ht
  field_simp
  linarith only [ht]

end Infra

end Kondo
