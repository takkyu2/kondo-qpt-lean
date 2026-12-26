module

public import Kondo.BridgeCriterion
public import Kondo.HubApply

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas


/-- A common one-particle test for the two ways of estimating the Hubbard
interaction. The split scale σ and temperature bound τ are dimensionless. -/
structure Screen (g u σ τ : ℝ) : Prop where
  pos : 0 < g
  nn : 0 ≤ u
  band : 0 < σ
  width : 8192*σ + 8*(8192*σ) ≤ 1
  criterion : ∀ {X V N : Type} [Fintype X] [Fintype V] [Fintype N]
    {π : X → V} {J : X → Dir → ℝ} {F L : X → X → ℝ} {w : BaseResponse J F L}
    {dt β : ℝ}, 0 < dt → 0 < β → τ*β ≤ 1 →
    Propagators π F L 8192 σ dt β → (∀ x, F x x = -(1/2)) →
    Wick.Factor N (diagonalSpin L) (8192*σ) → (∀ x a, |J x a| ≤ dt*g/4) →
    (∀ q x, |w.field q x| ≤ dt*g^3) → Law (dt*u) w → Noise.Gaussian (kernel (F-L)) 4 →
    ∃ c, Criterion c π (8192*σ) (8*(8192*σ)) (dt*u) w

variable {g u σ τ : ℝ}

theorem Weak.screen (h : Weak g u) : Screen g u (band 8192 g) (ceiling 8192*g^2) := by
  have hg := h.pos
  refine ⟨hg,h.nn,by unfold band; positivity,h.r1,?_⟩
  intro X V N iX iV iN π J F L w dt β hd hb ht p _ _ hj he hw hn
  exact h.criterion ⟨hg,by linarith only [h.cap],by norm_num,hd,hb,ht⟩ p hj he hw hn

theorem LinearRegime.screen (h : LinearRegime g u) :
    Screen g u (meshBand g) (2^59*g^2) := by
  have hg := h.pos
  refine ⟨hg,h.nn,by unfold meshBand; positivity,h.r1,?_⟩
  intro X V N iX iV iN π J F L w dt β hd hb ht p hf l hj he hw hn
  exact h.criterion ⟨hd,hb,ht⟩ p hf l hj he hw hn

theorem Screen.high {X D N : Type} [Fintype D] [Fintype N] {F L : X → X → ℝ}
    (h : Screen g u σ τ) {q : Field X → ℕ}
    (b : Noise.Tri D (kernel F) q 1)
    (l : Wick.Factor N (diagonalSpin L) (8192*σ)) :
    Noise.Gaussian (kernel (F-L)) 4 := by
  rw [show kernel (F-L) = kernel F - kernel L by ext x y; exact (kernel_sub F L x y).symm]
  have he := b.difference l.gram (pairing_skew _)
  have hp := l.pos
  have hl := h.width
  intro Y p K hk W
  exact (he hk W).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)

end Gas.Hub

end Kondo
