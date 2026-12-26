module

public import Kondo.SignBlocks

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace SpinSign

open Choi Fold Sectors

variable {V S I : Type} [Fintype V] [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
  {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u T x : ℝ}

def jump (f : S → S) (A : S → Duo I) : Whole S I :=
  Matrix.of fun i j => if j.1 = f i.1 then A i.1 i.2 j.2 else 0

omit [Fintype I] [Fintype S] [DecidableEq I] in
theorem jump_block (f : S → S) (A : S → Duo I) (s t : S) :
    blockAt (jump f A) s t = if t = f s then A s else 0 := by
  ext i j
  by_cases he : t = f s <;> simp [blockAt,jump,he]

omit [Fintype I] [Fintype S] [DecidableEq I] in
theorem jump_pos (f : S → S) (A : S → Matrix I I ℝ) (hx : 0 ≤ x) :
    Preserves (x • jump f (fun s => A s ⊗ₖ A s)) := by
  intro s t
  rw [block_scale,jump_block]
  split
  · exact (Choi.single (fun _ : Unit => A s)).scale hx
  simpa only [smul_zero] using (Choi.Good.zero (D := Unit) (I := I))

omit [DecidableEq I] in
theorem jump_act (f : S → S) (A : S → Duo I) (v : S × I × I → ℝ)
    (s : S) (z : I × I) :
    (jump f A *ᵥ v) (s,z) = (A s *ᵥ (fun y => v (f s,y))) z := by
  rw [mulVec,dotProduct,Fintype.sum_prod_type]
  rw [sum_eq_single (f s)]
  · simp only [jump,of_apply,↓reduceIte]; rfl
  · intro b _ hb; simp [jump,hb]
  simp

end SpinSign

end Kondo
