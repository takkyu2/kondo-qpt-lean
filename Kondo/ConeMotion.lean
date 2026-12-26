module

public import Kondo.ConeMix
public import Kondo.ConeBound
public import Kondo.SliceFlow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

variable (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
  (h : LocalCost o (H o J g u) r) (hr : ∀ i, ∑ j, (reach J i j : ℝ) ≤ 7)

include ho hj h hr in
theorem motion_anti {x y : ℝ} (hx : |x| * (2*r) ≤ 1/39) (hy : |y| * (2*r) ≤ 1/39)
    (i j : Label V) :
    Cap (anti (Slab.motion (H o J g u) (leg o i) x) (Slab.motion (H o J g u) (leg o j) y))
      (fare J i.1 j.1) := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u hj)
  exact anti_limit (ray_sum L h ho i hx (by norm_num)) (ray_sum L h ho j hy (by norm_num))
    (toll_sum hr i.1 j.1) (toll_nn _ _) (charge_pair ho hj rfl h hx hy i j)

def invertLeg (j : Label V) : Label V := (j.1,j.2.1,!j.2.2)

theorem leg_flip (o : V → ℕ) (j : Label V) : (leg o j)ᵀ = leg o (invertLeg j) := by
  cases he : j.2.2 <;> simp [leg,invertLeg,he]

theorem moving_eq (A : Op V) (o : V → ℕ) (t s : ℝ) (i : Label V) :
    moving (-A) (leg o) t i s = Slab.motion A (leg o i) (-(s*t)) := by
  simp only [moving,Slab.motion,smul_neg,neg_smul,neg_neg]

theorem moving_t (ha : Aᵀ = A) (o : V → ℕ) (t s : ℝ) (i : Label V) :
    (moving (-A) (leg o) t i s)ᵀ = Slab.motion A (leg o (invertLeg i)) (s*t) := by
  simp only [moving_eq,Slab.motion,transpose_mul,← Matrix.exp_transpose,transpose_smul,ha,
    leg_flip,neg_neg,mul_assoc]

end Pulse

end Kondo
