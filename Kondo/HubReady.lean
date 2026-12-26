module

public import Kondo.HubWeight
public import Kondo.HubRough
public import Kondo.NoiseEquation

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
  {F L K : X → X → ℝ} {u r e m a T : ℝ} {s : Spins π} {S : Finset V}
  {f : Obs X} {W A : List (Field X)} {v : View J F L} {c : Rates X V}
  {q o t : Bool} {x y : X} {B : Series X}

structure Stage (c : Rates X V) (π : X → V) (r u : ℝ) (v : View J F L) : Prop
    extends Fits c π r v where
  law : Law u v.r
  noisy : Noise.Gaussian (kernel (F-L)) 4
  r1 : r ≤ 1
  j4 : ∀ x i, |J x i| ≤ c.j/4
  interaction : ∀ x, 2000*|u| *(∑ y, c.H x y) ≤ 1/8

structure Ready (c : Rates X V) (π : X → V) (r u : ℝ) (v : View J F L) : Prop
    extends Stage c π r u v where
  smallU : ∀ x, |u| * (∑ y, c.H x y) ≤ min r c.δ / 2^22
  back : ∀ x y, |u| * (∑ z, c.H x z * c.K y z) ≤ r^2 / 2^22

theorem Stage.fee (h : Stage c π r u v) (x : X) :
    36*c.j*(∑ y, c.H x y) + 2000*|u| *(∑ y, c.H x y) ≤ 2 := by
  linarith only [h.row x,h.interaction x]

theorem Pack.rough (v : View J F L) (s : Spins π) (hr : 0 < r)
    (h1 : r ≤ 1) (hm : 1 ≤ m) (e : ℝ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ (d : Pack s) A, |d.val v e A| ≤ a * d.w r e m * 8^A.length := by
  obtain ⟨a,ha,hg⟩ := test_rough v hr
  refine ⟨a/r,by positivity,fun d A => ?_⟩
  refine (part_wide e v d.tag d.obs d.tail A).trans ((hg d.tag d.obs d.good.norm _).trans ?_)
  rw [List.length_append,List.length_map,List.length_map,pow_add]
  have h₁ : r^d.tail.length * r ≤ d.w r e m := by
    have hM := (mass_bounds hr h1 e d.tail).1
    have hp : 0 ≤ mass r e d.tail := le_trans (by positivity) hM
    exact hM.trans ((le_mul_of_one_le_left hp hm).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hm) hp)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))))
  have hw := d.w_pos hr (zero_le_one.trans hm) e
  have h₂ := pow_le_pow_left₀ hr.le (show r ≤ 8 by linarith) A.length
  calc
    _ = a/r * (r^d.tail.length * r) * r^A.length := by field_simp
    _ ≤ _ := by gcongr

end Gas.Hub

end Kondo
