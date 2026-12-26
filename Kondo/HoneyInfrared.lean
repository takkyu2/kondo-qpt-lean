module

public import Kondo.JointPass

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

theorem honey_infrared (g : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^22)
    (W : Bool × ℤ × ℤ → Bool × ℤ × ℤ → ℝ)
    (hW : SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) g 0) W) :
    ∃ b, 0 ≤ b ∧ b ≤ 1/4 ∧
      (∀ i, Tendsto (fun j => honeySign i * honeySign j * W i j) cofinite (𝓝 b)) ∧
      ∀ (m : ℕ), 1 < m → ∀ a q ε : ℝ, 0 < a → a ≤ 1/256 → 0 < q → 0 < ε →
      ∀ M : ℕ, ∃ L ≥ M,
        let K := freeK (honeyJ L) (g/20)
        let T := (1/3:ℝ) • Matrix.of (honeyJ L)
        let N := (Fintype.card (Honey L) : ℝ)
        let A := (∑ i, ∑ j, K i j)/N
        let D := offMass K/N
        let c := 1/12+0.000037/D
        let joint := fun U e (τ : Honey L → ℝ) => Readout.Eigen K U e ∧ ∀ i, (T^2) *ᵥ U i = τ i • U i
        0.0333 ≤ D ∧ D ≤ A ∧ A ≤ 0.338 ∧ (∃ U e τ, joint U e τ) ∧
        ∀ U e τ, joint U e τ → ∀ r : ℝ, 0 ≤ r →
        (∀ i, max 0 (1-e i/D-e i/D/(2*q)) ≤ (1-e i/A)^2 * τ i^m + r) →
        let cost := fun d : ℝ =>
          (1-Real.sqrt (1-2*(q*min (max 0 (1-d)) (d/(2*q))/d))) * Real.sqrt d / q
        let v := Real.sqrt ((1/(6*a)+32*a)*((A-D)/4+D*c+0.02606*exchangeErrorScale g))
        let R := (Real.sqrt 2*((5/6:ℝ)*(1/Real.sqrt ((m:ℝ)-1)))+(5/12:ℝ)/m)/2
        c-Real.sqrt c*((∑ i, cost (e i/D))/N)-(0.05328*exchangeErrorScale g+ε)/(q*D)-r/4-
          (v*R+2*(0.02606*exchangeErrorScale g+5.83*a^2)+a/32+ε)/A ≤ b := by
  obtain ⟨b,hb,hb',_,hw,_⟩ := honey_distance g hg (by linarith) W hW
  refine ⟨b,hb,hb',hw,?_⟩
  intro m hm a q ε ha ha' hq hε M
  obtain ⟨ρ,φ,hρ,hφ,hy⟩ := hW
  have h1 := Diffusion.large hg hl ha ha' hm hb hε hφ hρ hy (hw Diffusion.origin)
  have h2 := hφ.tendsto_atTop.eventually (Diffusion.control hg hl)
  have h3 := hφ.tendsto_atTop.eventually (Infra.honey hg hl hε)
  obtain ⟨n,hn,hh,hs,ht⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop M)).and
    (h1.and (h2.and h3))).exists
  obtain ⟨hK,hd,hu⟩ := hs
  obtain ⟨_,hc,he⟩ := ht _ (hρ _)
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.0333) hd
  refine ⟨φ n,hn,hd,Joint.count_le hK,hu,Joint.honey_basis (by positivity) hK,?_⟩
  intro U e τ h r hr hv
  have hc' : 0 < (1:ℝ)/12+0.000037/Infra.count (freeK (honeyJ (φ n)) (g/20)) := by positivity
  exact Joint.pass hK hg ha hp hc' hc hb hm hq hε (hρ _).1.1
    (honey_bip _).1 (show Joint.Bands _ _ U e τ from h) hr hv (he U e h.1 q hq) hh

end Kondo
