module

public import Kondo.BitMirror

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold Clifford Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {J : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  (hw : Wall J η l r σ) (hp : bipartite J η)

def slabStep (o : V → ℕ) (A : Op V) (a : ℝ) (v : V → ℝ) :=
  stepOp o A (a/2) ((a^2)⁻¹ • v)

def slabTrace (o : V → ℕ) (J : V → V → ℝ) (g u a : ℝ) (n : ℕ) (v : V → ℝ) :=
  trace ((slabStep o (H o J g u) a v)^n)

theorem calc_cost (a : ℝ) (ha : 0 < a) (n : ℕ) (k : W → ℝ) :
    (n : ℝ) * (4 * (a/2)^2 * ∑ i, (((a^2)⁻¹ • k) i)^2) =
      (n : ℝ)/a^2 * ∑ i, (k i)^2 := by
  rw [← mul_assoc,Finset.mul_sum,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by
    simp only [Pi.smul_apply,smul_eq_mul]
    field_simp
    ring

include hw hp in
theorem slab_reflect {o : V → ℕ} (ho : Function.Injective o)
    (hj : ∀ i j, J i j = J j i) (g u : ℝ) {a : ℝ} (ha : 0 < a)
    {n : ℕ} (hn : n ≠ 0) (k : W → ℝ) (f b c : V → ℝ)
    (hl : ∀ i, f (l i) = b (l i) + k i * wallJ J η l r σ i)
    (hr : ∀ i, f (r i) = c (r i) + k i * wallJ J η l r σ i)
    (hb : ∀ i, b (r i) = -b (l i)) (hc : ∀ i, c (l i) = -c (r i)) :
    let Z := slabTrace o J g u a n
    (Z f)^2 ≤ Real.exp ((n:ℝ)/a^2 * ∑ i, (k i)^2) * (Z b * Z c) := by
  rw [← calc_cost a ha n k]
  apply reflect_step hw hp ho hj g u (half_pos ha) hn ((a^2)⁻¹ • k)
    ((a^2)⁻¹ • f) ((a^2)⁻¹ • b) ((a^2)⁻¹ • c)
  · intro i; simp [hl,mul_add,mul_assoc]
  · intro i; simp [hr,mul_add,mul_assoc]
  · intro i; simp [hb]
  intro i; simp [hc]

end Pulse

end Kondo
