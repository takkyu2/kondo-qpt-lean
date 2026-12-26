module

public import Kondo.NoiseTest

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick

variable {I J D V : Type} {C : I → I → ℝ} {G H : List I → ℝ}
  {p : J → I} {a : J → ℝ} {K : J → J → ℝ} {W : List J}
  {r s b m t : ℝ}

theorem Test.mono (hb : 0 ≤ b) (hr : 0 ≤ r) (h : Test C b r m G) (hl : m ≤ s) :
    Test C b r s G :=
  fun {_ _ _ _} hk W => (h hk W).trans
    (mul_le_mul_of_nonneg_right hl (price_nn hb hr hk.1 W))

theorem Test.add (h : Test C b r m G) (k : Test C b r s H) : Test C b r (m+s) (G+H) := by
  intro J p a K hk W
  rw [← read_apply,map_add,read_apply,read_apply,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h hk W) (k hk W))

theorem Test.smul (d : ℝ) (h : Test C b r m G) : Test C b r (|d| * m) (d • G) := by
  intro J p a K hk W
  rw [← read_apply,map_smul,read_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h hk W) (abs_nonneg _)

theorem test_sum {F : D → List I → ℝ} {z : D → ℝ} (S : Finset D)
    (h : ∀ i ∈ S, Test C b r (z i) (F i)) :
    Test C b r (∑ i ∈ S, z i) (∑ i ∈ S, F i) := by
  intro J p a K hk W
  rw [← read_apply,map_sum,Finset.sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h i hi hk W)

theorem Test.bound (h : Test C b r m G) (w : List I) :
    |G w| ≤ m*(b+r)^w.length := by
  have hk : Realized C id (fun _ => 1) (fun _ _ => 0) := by
    refine ⟨fun _ => zero_le_one,Unit,inferInstance,fun _ _ => 0,?_,?_⟩ <;>
      simp [dotProduct]
  simpa only [mix_actual,price,mul_one,weight_const] using h hk w

end Noise

end Kondo
