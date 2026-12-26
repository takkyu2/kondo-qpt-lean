module

public import Kondo.CeilRaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {X V : Type} [Fintype X] [Fintype V] {π : X → V} {F L : X → X → ℝ}
  {g B σ dt β : ℝ} {J : X → Dir → ℝ} {u : Response J F L}

def band (B g : ℝ) := 64*B*g
def width (B g : ℝ) := B * band B g
def ceiling (B : ℝ) := 2^32 * B^4

structure Range (g B dt β : ℝ) : Prop where
  g0 : 0 < g
  g1 : g ≤ 1
  B1 : 1 ≤ B
  step : 0 < dt
  temp : 0 < β
  small : ceiling B * g^2 * β ≤ 1

def guardH (F L : X → X → ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y => |(F-L) x y| + |(F-L) y x|

structure Propagators (π : X → V) (F L : X → X → ℝ) (B σ dt β : ℝ) : Prop where
  mesh : ∀ i, (slots π i).card * dt = β
  high : ∀ x, σ * (dt * ∑ y, guardH F L x y) ≤ B
  pin : ∀ x i, dt * (∑ y ∈ slots π i, guardH F L x y) ≤ B
  sq : ∀ x, dt * (∑ y, guardH F L x y ^ 2) ≤ B
  low : ∀ o x, dt * (∑ y, |orientKernel L o x y|) ≤ B*β

theorem Range.B0 (h : Range g B dt β) : 0 < B := zero_lt_one.trans_le h.B1

theorem Range.band_pos (h : Range g B dt β) : 0 < band B g :=
  mul_pos (mul_pos (by norm_num) h.B0) h.g0

theorem Range.width_pos (h : Range g B dt β) : 0 < width B g := mul_pos h.B0 h.band_pos

theorem Range.bound (h : Range g B dt β) {n : ℕ} (hn : n ≤ 4) :
    B^n * g^2 * β ≤ 1/2^32 := by
  have hp := h.temp
  have hb := h.B0
  have hh : B^n * g^2 * β ≤ B^4 * g^2 * β := by gcongr; exact h.B1
  have hs := h.small
  unfold ceiling at hs
  linarith only [hh,hs]

theorem Range.diagonal (h : Range g B dt β) :
    2 * β * (g^3 + 24*g*(width B g + 8*width B g)^2) ≤ min 1 (band B g) / 16 := by
  have hr : g ≤ band B g := by
    rw [band]
    exact le_mul_of_one_le_left h.g0.le (by linarith [h.B1])
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_min h.g1 hr) (by norm_num))
  have h₁ := mul_le_mul_of_nonneg_left (h.bound (n := 0) (by decide)) h.g0.le
  have h₂ := mul_le_mul_of_nonneg_left (h.bound (n := 4) (by decide)) h.g0.le
  unfold width band
  linarith only [h₁,h₂,h.g0]

end Gas

end Kondo
