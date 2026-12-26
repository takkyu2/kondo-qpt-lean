module

public import Kondo.HoneyInfrared
public import Kondo.HoneyDispersion
public import Kondo.RadialNumbers

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

theorem honey_price (g : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^22)
    (W : Bool × ℤ × ℤ → Bool × ℤ × ℤ → ℝ)
    (hW : SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) g 0) W) :
    ∃ b, 0 ≤ b ∧ b ≤ 1/4 ∧
      (∀ i, Tendsto (fun j => honeySign i * honeySign j * W i j) cofinite (𝓝 b)) ∧
      ∀ M : ℕ, ∃ L ≥ M,
        let K := freeK (honeyJ L) (g/20)
        let T := (1/3:ℝ) • Matrix.of (honeyJ L)
        let N := (Fintype.card (Honey L) : ℝ)
        let D := offMass K/N
        let q := (0.00225:ℝ)
        let cost := fun d : ℝ =>
          (1-Real.sqrt (1-2*(q*min (max 0 (1-d)) (d/(2*q))/d))) * Real.sqrt d / q
        let joint := fun U e (τ : Honey L → ℝ) => Readout.Eigen K U e ∧ ∀ i, (T^2) *ᵥ U i = τ i • U i
        (∃ U e τ, joint U e τ) ∧ ∀ U e τ, joint U e τ →
          0.0542-0.2892*((∑ i, cost (e i/D))/N) ≤ b := by
  obtain ⟨b,hb,hb',hw,hh⟩ := honey_infrared g hg hl W hW
  refine ⟨b,hb,hb',hw,?_⟩
  intro M
  have hs := Reverse.eventually_size (show 0 < g/20 by positivity)
    (by linarith : g/20 ≤ 1/80000000)
  obtain ⟨m,hm⟩ := eventually_atTop.1 hs
  obtain ⟨L,hL,_,_,_,hx,hy⟩ := hh 54000 (by decide) (1/256) 0.00225 (1/10000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (max M m)
  have hv := hm L ((le_max_right M m).trans hL)
  obtain ⟨hr,ha,_,_,hk,hD,hD'⟩ := Radial.parameters hv
  refine ⟨L,(le_max_left M m).trans hL,hx,?_⟩
  intro U e τ he
  have hp : 0 ≤ Infra.charge e (Infra.count (freeK (honeyJ L) (g/20))) 0.00225 := by
    apply div_nonneg _ (by positivity)
    exact sum_nonneg fun i _ => Infra.bill_nn (by norm_num) (div_nonneg
      (Readout.Eigen.pos he.1 hr.sym hr.nn i) (by linarith only [hD]))
  exact (Radial.numbers ha hD hD' hk (DOS.small hg hl).error_le hp).trans
    (hy U e τ he 0.000135 (by norm_num) (Radial.low_bound hv he))

end Kondo
