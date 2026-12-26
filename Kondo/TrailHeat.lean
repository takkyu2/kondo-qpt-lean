module

public import Kondo.TrailData

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

theorem leg_motion (m : Mild o J g u a) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) (a/2))
    (l : Label V) :
    Cap (Slab.motion (H o J g u) (leg o l) s) 2 := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u m.sym)
  have h := Slab.bare m.inj m.sym m.diag (by norm_num : (0:ℝ) ≤ 3) m.row m.g0 m.u0
    (show 2*3+(3*g/4+u/2) ≤ 8 by linarith [m.onsite])
  have ht : |s| * (2*8) ≤ (1:ℝ)/2 := by
    rw [abs_of_nonneg hs.1]
    linarith [hs.2,m.small]
  have hh := ray_sum L h m.inj l ht (by norm_num)
  exact (Cap.series (fun n => ray_cap h m.inj l n ht) hh
    (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))).mono (by norm_num)

theorem motion_mul (A X Y : Op V) (s : ℝ) :
    Slab.motion A (X*Y) s = Slab.motion A X s * Slab.motion A Y s := by
  simp only [Slab.motion,neg_smul,mul_assoc]
  rw [← mul_assoc (exp (-(s • A))) (exp (s • A)),exp_cancel,one_mul]

theorem motion_sum {D : Type} (A : Op V) (F : D → Op V) (S : Finset D) (s : ℝ) :
    Slab.motion A (∑ x ∈ S, F x) s = ∑ x ∈ S, Slab.motion A (F x) s := by
  simp [Slab.motion,Finset.sum_mul,Finset.mul_sum]

theorem motion_scale (A X : Op V) (s b : ℝ) :
    Slab.motion A (b • X) s = b • Slab.motion A X s := by
  simp [Slab.motion]

theorem link_motion (m : Mild o J g u a) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) (a/2))
    (i j : V) :
    Cap (Slab.motion (H o J g u) (link o i j) s) 8 := by
  rw [link,← neg_one_smul ℝ, motion_scale,motion_sum]
  have hh (b : Bool) : Cap (Slab.motion (H o J g u) ((c o i b)ᵀ * c o j b) s) (2*2) := by
    rw [motion_mul]
    exact (leg_motion m hs (i,b,true)).mul (leg_motion m hs (j,b,false))
  exact ((Cap.sum univ (fun b _ => hh b)).scale (-1)).mono (by norm_num)

end Growth

end Kondo
