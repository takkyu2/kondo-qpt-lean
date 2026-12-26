module

public import Kondo.WavePrice
public import Kondo.WaveFloor
public import Kondo.ModeFinal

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

theorem initial [Nonempty V] (hl : 0.0333*Fintype.card V ≤ offMass K)
    (hx : offMass K/12+0.000037*Fintype.card V ≤ offMoment K η ω) :
    0.0333 ≤ count K ∧ 1/12 + 0.000037/count K ≤ moment K η ω := by
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  have hd : 0.0333 ≤ count K := (le_div_iff₀ hn).mpr hl
  have hp : 0 < count K := lt_of_lt_of_le (by norm_num) hd
  exact ⟨hd,base rfl (mul_div_cancel₀ _ hp.ne').symm hn hp hx⟩

theorem honey {g ε : ℝ} (hg : 0 < g) (ht : g ≤ 1/2^22) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ ω, Ground (H (ordering _) (honeyJ L) g 0) ω →
      let K := freeK (honeyJ L) (g/20)
      let D := count K
      let C := moment K honeyColor ω
      0.0333 ≤ D ∧ 1/12+0.000037/D ≤ C ∧
      ∀ U e, Eigen K U e → ∀ q, 0 < q →
        C-√C*charge e D q-(0.05328*exchangeErrorScale g+ε)/(q*D) ≤
          bottom U e honeyColor ω D q := by
  obtain ⟨N,hN⟩ := honey_modes g hg ht ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (80000/g)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop N] with L hm hn ω hw
  have hv : 80000 ≤ ((L:ℝ)+3)*g := by
    rw [← div_le_iff₀ hg]
    linarith [show (M:ℝ) ≤ L by exact_mod_cast hm]
  obtain ⟨_,h1,_,h2⟩ := honey_dimer L g hg ht hv
  obtain ⟨hd,hc⟩ := initial h1 (h2 ω hw)
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.0333) hd
  exact ⟨hd,hc,fun _ _ he _ hq => account (hN L hn ω hw) he hp
    (le_trans (by positivity) hc) hq⟩

end Infra

end Kondo
