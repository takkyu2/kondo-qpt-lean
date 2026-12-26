module

public import Kondo.RouteCert

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

def Local (t z : Z) (v : ℕ) := ∀ {m : ℕ} {d : ℝ}, CWalk.Size m d →
  (v:ℝ)/10^9 ≤ Cubic.kernel m d (loc m t z)

variable {a b : ℕ → ℕ} {i j k : ℤ} {v : ℕ}

theorem finish {P K u : ℝ} (hu : 0 < u)
    (hp : ((1000*v+1:ℝ)/10^12) * (2*u) ≤ P)
    (hk : π/u * P - 1/10^12 ≤ π * (2*K)) : (v:ℝ)/10^9 ≤ K := by
  have he := mul_le_mul_of_nonneg_left hp (show 0 ≤ π/u by positivity)
  rw [show π/u * ((1000*v+1:ℝ)/10^12 * (2*u)) = π * ((1000*v+1:ℝ)/10^12 * 2)
    by field_simp] at he
  apply (mul_le_mul_iff_right₀ pi_pos).mp
  linarith only [he,hk,pi_gt_three]

theorem from_even (ha : Rep 0 a i j k) (hl : l ≤ 1000) (hn : Inside 12 (v3 i j k))
    (hc : CheckE a l v) : Local 0 (v3 i j k) v := by
  intro m d h
  refine finish (u := 4*√6) (by positivity) ?_ (even_cost h hn hl)
  linarith only [hc.pay ha.even]

theorem from_odd (ha : Rep 1 a i j k) (hb : Rep 1 b (i+1) j k) (hi : 0 ≤ i)
    (hl : l ≤ 1000) (hn : Inside 12 (v3 i j k))
    (hc : CheckO (diff a b) l v) : Local (E 0) (v3 i j k) v := by
  intro m d h
  refine finish (u := 14*√7) (by positivity) ?_ (odd_cost h hn hl (show 0 ≤ v3 i j k 0 from hi))
  linarith only [hc.pay (ha.odd hb hi)]

end Routes

end Kondo
