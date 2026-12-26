module

public import Kondo.WaveBasis

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

variable {x : V} {e : D → ℝ} {w : D → V → ℂ}

def avg (f : D → ℝ) := (∑ k, f k)/(Fintype.card D : ℝ)

theorem Modes.q [Nonempty D] (h : Modes J x e w)
    (hj : ∀ i j, J i j = J j i) (hs : 0 < s) :
    qSq J x s = avg (fun k => (s^2 + e k^2)⁻¹) := by
  let B := (freeR J s)ᴴ * freeR J s
  have h1 : (∑ k, (B *ᵥ w k) x) =
      ∑ k, (↑((s^2 + e k^2)⁻¹):ℂ) := by
    apply sum_congr rfl
    intro k _
    unfold B
    rw [inv_mode hj hs (h.eigen k),Pi.smul_apply,smul_eq_mul,h.unit,mul_one]
  have h2 : (∑ k, (B *ᵥ w k) x) = B x x * Fintype.card D := by
    simp only [mulVec,dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,h.sum]
    simp [mul_ite]
  rw [avg,eq_div_iff (by positivity : (Fintype.card D:ℝ) ≠ 0)]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  rw [h2] at h1
  unfold B at h1
  rw [gram_entry] at h1
  exact h1

end DOS

end Kondo
