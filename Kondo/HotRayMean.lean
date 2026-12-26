module

public import Kondo.HotReach
public import Kondo.HotRay

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Hot

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X Y B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m n : ℕ}
  {S R : Finset V} {i j : V}

open Slab Pulse

theorem ray_mean (l : Mild o J g u) {b d : ℝ} {p : Bool} (hw : Bound o ω d)
    (hy : GradedOn o S p Y) (hb : Cap Y b) (hx : Confined o {i} X)
    (hp : GradedOn o {i} p X) (ha : Cap X 1) (ht : 512 ≤ T) (n : ℕ) :
    |ω (ray (H o J g u) X (1/T) n * Y)| ≤ 2 * d * 2^S.card * b * (1/8)^n := by
  have hd := hw.1
  have hb0 := hb.1
  have hT : 0 < T := by linarith
  rw [ray,smul_mul_assoc,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ (1/T)^n / n.factorial)]
  apply (mul_le_mul_of_nonneg_left (reach l hw hy hb hx hp ha (m := 1)
    (by simp) n) (by positivity : 0 ≤ (1/T)^n / n.factorial)).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (simplify_rise n ht)
    (by positivity : 0 ≤ 2*d*2^S.card*b))
  rw [pow_add,pow_succ]
  exact le_of_eq (by ring)

end Hot

end Kondo
