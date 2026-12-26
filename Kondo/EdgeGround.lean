module

public import Kondo.EdgeGeom
public import Kondo.EdgePower
public import Kondo.EdgeCases

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Mirror

variable {V : Type} [Fintype V] {A X : Op V} {ω : Op V →ₗ[ℝ] ℝ}

theorem compare_ev (o : V → ℕ) (hA : Aᵀ = A) (hX : Xᵀ = X) {a : ℝ} (ha : 0 < a)
    {c : ℝ} (ht : ∀ n : ℕ, n ≠ 0 →
      trace (X^n)^2 ≤ Real.exp (2*(n:ℝ)*c) * trace (slabStep o A a 0 ^ n)^2) :
    |minEnergy X| ≤ Real.exp (c - a * minEnergy A) := by
  rw [sub_eq_add_neg,← neg_mul,Real.exp_add]
  apply geo_comp (Nat.cast_nonneg (α := ℝ) (Fintype.card (Config V)))
    (Real.exp_pos _) (Real.exp_pos _)
  intro n hn
  have hx := root_le hX n
  obtain ⟨hz,hb⟩ := zero_power o hA ha (2*n)
  exact hx.trans ((trace_price ((pow_nonneg (sq_nonneg _) n).trans hx) hz
    (ht (2*n) (by omega))).trans (mul_le_mul_of_nonneg_left hb (by positivity)))

theorem compare_state (o : V → ℕ) (hA : Aᵀ = A) (hX : Xᵀ = X) {a : ℝ} (ha : 0 < a)
    {c : ℝ} (ht : ∀ n : ℕ, n ≠ 0 →
      trace (X^n)^2 ≤ Real.exp (2*(n:ℝ)*c) * trace (slabStep o A a 0 ^ n)^2)
    (hω : State ω) : |ω X| ≤ Real.exp (c - a * minEnergy A) := by
  have h1 := compare_ev o hA hX ha ht
  have h2 := compare_ev (X := -X) o hA (by rw [transpose_neg,hX]) ha (c := c) (by
    intro n hn
    rw [← neg_one_smul ℝ X,smul_pow,trace_smul,smul_eq_mul,mul_pow,← pow_mul,
      mul_comm n 2,pow_mul,neg_sq,one_pow,one_pow,one_mul]
    exact ht n hn)
  have hb := minEnergy_le (-X) hω
  rw [map_neg] at hb
  exact abs_le.mpr ⟨(abs_le.mp h1).1.trans (minEnergy_le X hω),
    by linarith only [hb,(abs_le.mp h2).1]⟩

theorem slab_ground (o : V → ℕ) (hA : Aᵀ = A) {a : ℝ} (ha : 0 < a)
    (w : V → ℝ) {d : ℝ} (ht : ∀ n : ℕ, n ≠ 0 →
      trace (slabStep o A a w ^ n)^2 ≤
        Real.exp ((n:ℝ)/a^2 * d / 2) * trace (slabStep o A a 0 ^ n)^2)
    (hω : State ω) :
    |ω (slabStep o A a w)| ≤ Real.exp (d/(4*a^2) - a * minEnergy A) := by
  apply compare_state o hA (transfer_symm _ _ _ _) ha _ hω
  intro n hn
  rw [show 2 * (n:ℝ) * (d/(4*a^2)) = (n:ℝ)/a^2 * d / 2 by field_simp;ring]
  exact ht n hn

end Pulse

end Kondo
