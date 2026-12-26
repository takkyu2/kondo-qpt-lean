module

public import Kondo.AxisUniform
public import Kondo.BlochSelect

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reef

open Real DOS Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


open Reverse Axis
variable {L : ℕ} {d : ℝ}

open MeasureTheory Diffusion

theorem same_origin (hd : Size L d) (p : Bool) (j : Point L) :
    freeK (honeyJ L) d (p,0) (p,j) = linkA L d j.1 j.2 := by
  have he (c : ℝ) (hc : 0 < c) :
      (∫ s in Set.Ioi c, pole (p,j) (p,0) s) =
      ∫ s in Set.Ioi c, pole (true,j) (true,0) s := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hp : 0 < s := hc.trans hs
    exact (poleA hp p j.1 j.2).trans (poleA hp true j.1 j.2).symm
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [linkA,← pole_eq,← pole_eq,Levels.tails,Levels.tails,he _ hd.pos,he _ (by
    have := hd.pos
    positivity)]

def loss (k : Torus N) (a b : ℂ) (j : Torus N) := ‖a-b*Bloch.phase k j‖^2

theorem loss_flip (a b : ℂ) (k j : Torus N) :
    loss k b a (-j) = loss k a b j := by
  unfold loss
  rw [← mul_one ‖b-a*Bloch.phase k (-j)‖,← phase_unit k j,← norm_mul,sub_mul,
    mul_assoc,← phase_right,neg_add_cancel,phase_zero,mul_one,norm_sub_rev]

theorem cross_origin (hd : Size L d) (k : Point L) (a b : ℂ) :
    (∑ j, freeK (honeyJ L) d (false,0) (true,j)*loss k b a j) =
      ∑ j, linkB L d j.1 j.2*loss k a b j := by
  rw [← Equiv.sum_comp (Equiv.neg (Point L)) (fun j =>
    freeK (honeyJ L) d (false,0) (true,j)*loss k b a j)]
  refine sum_congr rfl fun j _ => ?_
  have hh := free_invariant L hd.pos j (true,-j) (false,0)
  simp only [Matrix.of_apply,Diffusion.shiftBy,neg_add_cancel,zero_add] at hh
  change freeK (honeyJ L) d (false,0) (true,-j)*loss k b a (-j) = _
  rw [loss_flip,DOS.kernel_symmetric honey_symm,← hh,linkB]

end Reef

end Kondo
