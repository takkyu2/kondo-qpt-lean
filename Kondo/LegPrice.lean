module

public import Kondo.WeakBox

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

open Kondo.Flow Resp

variable {U : Matrix V V ℝ} {e y : V → ℝ} {m t : ℝ}

open Real

variable {a b d : ℝ} {x : V}

variable {η : V → ℝ}

variable {ℓ v : ℝ} {K : V → V → ℝ}

theorem Small.nonneg (h : Small g ℓ) : 0 ≤ ℓ := by linarith [h.low]

theorem Small.strip (h : Small g ℓ) : 1 ≤ 10/g := by
  rw [le_div_iff₀ h.pos]; linarith [h.tiny]

theorem Small.link (h : Small g ℓ) : 10/g * (g/20) = 1/2 := by
  have hp := h.pos
  field_simp
  ring

theorem Small.cost_le (h : Small g ℓ) (hm : 0 ≤ m) :
    bandCost (g/20) (10/g) (0.423*ℓ) m ≤ (0.012*g + 0.322*m)*ℓ := by
  have hp := h.pos
  have hl := h.low
  have hs : √(0.423*ℓ) ≤ 0.154*ℓ := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith only [hl,sq_nonneg (ℓ-18)]
  have ht : log (10/g) ≤ ℓ := by
    rw [h.scale]
    exact log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hp.le)
  have hh : 0.708 + 0.14*log (10/g) + 0.335*(0.423*ℓ) ≤ 0.322*ℓ := by linarith only [hl,ht]
  unfold bandCost
  linarith only [mul_le_mul_of_nonneg_left hs hp.le,mul_le_mul_of_nonneg_left hh hm,
    mul_nonneg hp.le h.nonneg]

theorem WeakBox.band (h : WeakBox J g ℓ) (hE : FreeModes J U e)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η) (hm : 0 ≤ m) (i : V) :
    bandLoss U e (10/g) 0 m i ≤ (0.012*g+0.322*m)*ℓ :=
  (band_cost hE hj hp h.mid.1 h.strip h.link hm i (h.col i)).trans (h.cost_le hm)

theorem WeakBox.source (h : WeakBox J g ℓ) (hE : FreeModes J U e)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η) (hs : s ∈ Set.Icc 0 g)
    (ha : a ≤ 0.001*g) :
    ForceChoice U e s 0 a (10/g) 0 (0.4375*s) (0.519*s+0.001*g) := by
  simp only [ForceChoice,Nat.cast_ofNat]
  refine Or.inr ⟨fun i => ?_, by linarith,by linarith⟩
  have hv := h.band hE hj hp (show 0 ≤ 3*s/4+0/2 by linarith [hs.1]) i
  linarith only [hv,mul_le_mul_of_nonneg_right hs.2 h.nonneg,h.linear]

theorem WeakBox.band_sharp (h : WeakBox J g ℓ) (hE : FreeModes J U e)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η) (hs : 0 ≤ s) (i : V) :
    bandLoss U e (10/g) 0 (0.4375*s) i ≤ (0.012*g+0.141*s)*ℓ := by
  have hv := h.band hE hj hp (show 0 ≤ 0.4375*s by positivity) i
  linarith only [hv,mul_nonneg hs h.nonneg]

end DOS

end Kondo
