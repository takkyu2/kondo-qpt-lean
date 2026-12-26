module

public import Kondo.BitNorm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse



theorem geo_comp {x c y d : ℝ} (hd : 0 ≤ d) (hc : 0 < c) (hy : 0 < y)
    (h : ∀ n : ℕ, n ≠ 0 → (x^2)^n ≤ c^(2*n) * (d*y^(2*n))) :
    |x| ≤ c*y := by
  have hp : 0 < (c*y)^2 := by positivity
  by_contra! hn
  have hr : 1 < x^2 / (c*y)^2 := by
    apply (one_lt_div hp).mpr
    simpa only [sq_abs] using pow_lt_pow_left₀ hn (by positivity) (by decide : 2 ≠ 0)
  obtain ⟨n,hg⟩ := pow_unbounded_of_one_lt (d+1) hr
  have hn0 : n ≠ 0 := by
    intro he
    rw [he,pow_zero] at hg
    linarith
  rw [div_pow,lt_div_iff₀ (pow_pos hp _),← pow_mul,mul_pow,add_mul,one_mul] at hg
  have he := h n hn0
  rw [mul_left_comm _ d] at he
  linarith only [he,hg,show 0 < c^(2*n)*y^(2*n) by positivity]

theorem trace_price {x y u : ℝ} {n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : x^2 ≤ Real.exp (2*(n:ℝ)*u) * y^2) :
    x ≤ Real.exp u ^ n * y := by
  apply (sq_le_sq₀ hx (by positivity)).mp
  rw [mul_pow,← Real.exp_nat_mul,sq (Real.exp _),← Real.exp_add,
    show (n:ℝ)*u+(n:ℝ)*u = 2*n*u by ring]
  exact ht

end Pulse

end Kondo
