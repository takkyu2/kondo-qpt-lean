module

public import Kondo.CenterRoutes
public import Kondo.CeilRaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype X] {π : X → V} {c : Rates X V}
  {H Q : Matrix X X ℝ} {j h δ B r u b dt g β T : ℝ}
  {P : X → Routes X} {K : X → X → ℝ} {D : V → V → ℝ}

structure Ladder (c : Rates X V) (Q : Matrix X X ℝ) (B : ℝ) : Prop where
  jp : 0 ≤ c.j
  hp : ∀ x y, 0 ≤ c.H x y
  symm : Qᵀ = Q
  nn : ∀ x y, 0 ≤ Q x y
  series : ∀ x z, c.H x z + 4096*c.j*(∑ y, c.H x y*Q y z) ≤ Q x z
  small : ∀ x, ∑ y, c.H x y^2 ≤ B
  sq : ∀ x, ∑ y, Q x y^2 ≤ 4*B

theorem make_ladder (hn : ∀ x y, 0 ≤ H x y) (hs : Hᵀ = H) (hj : 0 ≤ j)
    (hr : ∀ x, j*(∑ y, H x y) ≤ 1/2^14) (hb : 0 ≤ B)
    (h₂ : ∀ x, ∑ y, H x y^2 ≤ B) (h δ : ℝ) (K : X → X → ℝ) (D : V → V → ℝ) :
    ∃ Q, Ladder ⟨j,h,δ,H,K,D⟩ Q B := by
  have hl (x : X) : 24*(4096*j/12)*(∑ y, H x y) ≤ 1/2 := by
    linarith only [hr x]
  obtain ⟨Q,hq,hp,ha,hd⟩ := chain_kernel hn (by positivity) hl hs hb h₂
  rw [show 12*(4096*j/12) = 4096*j by ring] at ha
  exact ⟨Q,⟨hj,hn,hq,hp,ha,h₂,hd⟩⟩

def Ladder.paths (d : Ladder c Q B) (z : X) : Routes X where
  single x := Q x z
  both x := 4096*c.j*(∑ y, Q x y*Q y z^2)
  sn x := d.nn x z
  bn x := mul_nonneg (mul_nonneg (by norm_num) d.jp)
    (sum_nonneg fun y _ => mul_nonneg (d.nn x y) (sq_nonneg _))

theorem Ladder.reaches (d : Ladder c Q B) (z : X) : Reaches c (d.paths z) z := by
  refine ⟨fun x => d.series x z,fun x => ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) d.jp)
  have he : (∑ y, c.H x y*((d.paths z).both y + (d.paths z).single y^2)) =
      ∑ v, (c.H x v + 4096*c.j*(∑ y, c.H x y*Q y v))*Q v z^2 := by
    simp only [paths,add_mul,mul_add,Finset.mul_sum,Finset.sum_mul,sum_add_distrib]
    rw [sum_comm (f := fun y v => c.H x y * (4096*c.j * (Q y v * Q v z^2))),add_comm]
    congr 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he]
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (d.series x v) (sq_nonneg _)

end Gas.Hub

end Kondo
