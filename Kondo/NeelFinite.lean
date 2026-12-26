module

public import Kondo.NeelCharge
public import Kondo.NeelDefect
public import Kondo.NeelConstants
public import Kondo.SpringDimer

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

variable {ω : Op (Honey L) →ₗ[ℝ] ℝ}

theorem finite (hg : 0 < g) (hl : g ≤ 1/2^22) (hd : Size L (g/20))
    (hw : Ground (H (ordering _) (honeyJ L) g 0) ω)
    (hm : Modal (freeK (honeyJ L) (g/20)) honeyColor ω
      (Fintype.card (Honey L)*(0.05328*exchangeErrorScale g+1/10000000000)))
    (ht : let K := freeK (honeyJ L) (g/20)
      value K*(corr (walk L) K honeyColor ω 54000 - b) ≤
        elapsed K honeyColor ω g (1/256) * remainder 54000 + 2*penalty g (1/256) +
          (1/256)/32 + 1/10000000000) : 0.0026 ≤ b := by
  let K := freeK (honeyJ L) (g/20)
  have hh := Spring.c_bound hg hl hd hw
  have hp : 0 < Infra.moment K honeyColor ω := lt_of_lt_of_le (by norm_num) hh
  have hn : 0 < (Fintype.card (Honey L):ℝ) := by positivity
  have hD := Shoal.count_pos hd
  have hc : 0 < offMoment K honeyColor ω := by
    have hc := (div_pos_iff_of_pos_right hD).mp hp
    exact (div_pos_iff_of_pos_right hn).mp hc
  obtain ⟨hr,ha,_,_,hk,h1,h2⟩ := Radial.parameters hd
  obtain ⟨U,e,τ,he⟩ := Joint.honey_basis hd.pos hr
  have h3 := Shoal.estimates hd hg hw he hc
  have h4 := (extract hm he.1 hD hp hn rfl rfl h3 (Gull.physical hd he)).trans
    (bottom_le hd he hw.1.1)
  have h5 := numbers ha h1 h2 hk (DOS.small hg hl).error_le hh
  dsimp only at ht h5
  rw [Joint.elapsed_eq hr hg hD hp.le] at ht
  have h6 := mul_le_mul_of_nonneg_left (Joint.rem_le (by decide : 1 < (54000:ℕ)))
    (show 0 ≤ Joint.slope (value K) (Infra.count K) (Infra.moment K honeyColor ω)
      g (1/256) from sqrt_nonneg _)
  have h7 : corr (walk L) K honeyColor ω 54000 - b ≤
      (Joint.slope (value K) (Infra.count K) (Infra.moment K honeyColor ω) g (1/256)*
        Joint.rem 54000+2*penalty g (1/256)+(1/256)/32+1/10000000000)/value K := by
    rw [le_div_iff₀ hr.pos]
    linarith only [ht,h6]
  linarith only [h4,h5,h7]

end Neel

end Kondo
