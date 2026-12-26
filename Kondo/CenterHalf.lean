module

public import Kondo.TableIdentity
public import Kondo.ModeFlip

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas


variable {V X : Type} [Fintype V] {J : V → V → ℝ} {η : V → ℝ}

/-- Half filling at coincident times, including possible zero modes. -/
theorem half_grid (hp : bipartite J η) (E : Levels (oneBody J))
    (T : ℝ) {n : ℕ} (x : Slot V n) : onGrid E T n x x = -(1/2) := by
  have hh := DOS.mode_reflect E hp (fermi T) x.2
  simp only [fermi_reflect,sub_mul,one_mul,sum_sub_distrib] at hh
  have hu : (∑ i, E.U x.2 i ^ 2) = 1 := by
    have he := congrArg (fun A : Matrix V V ℝ => A x.2 x.2) E.right
    simpa [Matrix.mul_apply,sq] using he
  have he : onGrid E T n x x = -(∑ i, fermi T (E.e i)*E.U x.2 i^2) := by
    unfold onGrid freeGrid
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp
    ring
  linarith only [hh,hu,he]

omit [Fintype V] in
theorem factor_entry {N : Type} [Fintype N] {L : X → X → ℝ} {b : ℝ}
    (l : Wick.Factor N L b) (x y : X) : |L x y| ≤ b^2 := by
  rw [← l.eq,sq]
  exact (dot_le _ _).trans (mul_le_mul (l.rows _) (l.cols _) (nonneg _) l.pos)

end Gas.Hub

end Kondo
