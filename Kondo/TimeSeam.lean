module

public import Kondo.TimeFactor

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {T D V : Type} [DecidableEq T] [DecidableEq D] [Fintype D] [Fintype V]
  {o : T → ℕ} {C : T → D → ℝ → Op V} {w : T → ℝ}
  {A : Finset T} {i : T} {S R : Finset (T × D × D)}

namespace Cloud

variable (F : Cloud T D V)

variable [Fintype T] {q p : Branch T D → ℝ} {z : T → ℝ}

theorem assembled (o : T → ℕ) (w : T → ℝ) :
    pack (branchTerm o F.path w) univ = assemble o (total F.path) w := by
  simpa [line_one] using branch_line o F.cont w 1

theorem positive (ho : Function.Injective o) (d : Dilute F.mask (F.charge w) q) :
    0 < minEnergy (assemble o (total F.path) w) := by
  rw [← F.assembled]
  apply pack_pos (F.pieces ho w) d
  intro s
  rw [branch_line _ F.cont,assemble_sym]

omit [DecidableEq D] [Fintype D] [Fintype T] in
theorem same (G : Cloud T D V) (o : T → ℕ)
    (h : ∀ x ∈ S, F.path x.1 x.2.1 = G.path x.1 x.2.1 ∧
      F.path x.1 x.2.2 = G.path x.1 x.2.2 ∧ w x.1 = z x.1) :
    pack (branchTerm o F.path w) S = pack (branchTerm o G.path z) S :=
  sum_congr rfl fun _ hs => branch_congr (fun x hx => h x (mem_powerset.mp hs hx))

theorem seam (G : Cloud T D V) (ho : Function.Injective o)
    (d : Dilute F.mask (F.charge w) q) (d' : Dilute G.mask (G.charge z) p)
    (h : ∀ x ∈ S, F.path x.1 x.2.1 = G.path x.1 x.2.1 ∧
      F.path x.1 x.2.2 = G.path x.1 x.2.2 ∧ w x.1 = z x.1) :
    let b := 3 * (∑ x ∈ univ \ S, q x) + 3 * (∑ x ∈ univ \ S, p x)
    Below (assemble o (total F.path) w) (Real.exp b • assemble o (total G.path) z) := by
  refine Relative.order ?_ (Real.exp_pos _).le (G.positive ho d') (assemble_sym _ _ _)
    (assemble_sym _ _ _)
  intro v
  have ha := (erase_many (F.pieces ho w) d (subset_univ S) v).1
  have hb := (erase_many (G.pieces ho z) d' (subset_univ S) v).2
  rw [F.assembled,F.same G o h] at ha
  rw [G.assembled] at hb
  rw [Real.exp_add,mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)

end Cloud

end Polymer

end Kondo
