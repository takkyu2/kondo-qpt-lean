module

public import Kondo.CeilScale

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L : X → X → ℝ} {g dt β u : ℝ} {w : BaseResponse J F L}

def rad (g : ℝ) := width 8192 g + 8*width 8192 g

structure Weak (g u : ℝ) : Prop where
  pos : 0 < g
  cap : g ≤ 1/2^72
  nn : 0 ≤ u
  size : u ≤ g^2

theorem Weak.r1 (h : Weak g u) : rad g ≤ 1 := by
  unfold rad width band
  linarith only [h.cap]

theorem Weak.cost (h : Weak g u) (hd : 0 < dt) : 2000*|dt*u| ≤ 24*(dt*g)*band 8192 g := by
  rw [abs_of_nonneg (mul_nonneg hd.le h.nn),band]
  linarith only [mul_le_mul_of_nonneg_left h.size hd.le,mul_nonneg hd.le (sq_nonneg g)]

theorem Weak.first (h : Weak g u) (hd : 0 < dt) {a : ℝ} (ha : 0 ≤ a)
    (hr : 24*(dt*g)*a ≤ 1/2) :
    |dt*u| * a ≤ min (rad g) (band 8192 g) / 2^22 := by
  rw [abs_of_nonneg (mul_nonneg hd.le h.nn),le_div_iff₀ (by norm_num),le_min_iff]
  unfold rad width band
  have h₁ := mul_le_mul_of_nonneg_left h.size (mul_nonneg hd.le ha)
  have h₂ := mul_le_mul_of_nonneg_left hr h.pos.le
  constructor <;> linarith only [h₁,h₂,h.pos]

theorem Weak.second (h : Weak g u) (hd : 0 < dt) {P Q : X → X → ℝ}
    (hp : ∀ x, ∑ z, P x z ^ 2 ≤ 8192/dt)
    (hq : ∀ y, ∑ z, Q y z ^ 2 ≤ 4*(8192/dt)) (x y : X) :
    |dt*u| * (∑ z, P x z * Q y z) ≤ rad g ^ 2 / 2^22 := by
  have hh : 2*(∑ z, P x z * Q y z) ≤ (∑ z, P x z ^ 2) + ∑ z, Q y z ^ 2 := by
    rw [Finset.mul_sum,← sum_add_distrib]
    exact sum_le_sum fun z _ => by linarith only [sq_nonneg (P x z-Q y z)]
  have he : (∑ z, P x z * Q y z) ≤ 20480/dt := by
    simp only [div_eq_mul_inv] at hp hq ⊢
    linarith only [hh,hp x,hq y]
  rw [abs_of_nonneg (mul_nonneg hd.le h.nn)]
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg hd.le h.nn)).trans ?_
  rw [show dt*u*(20480/dt) = 20480*u by field_simp]
  unfold rad width band
  linarith only [h.size,sq_nonneg g]

end Gas.Hub

end Kondo
