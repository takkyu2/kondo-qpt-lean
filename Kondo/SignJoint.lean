module

public import Kondo.SignLimit
public import Kondo.SignJump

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

omit [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S] in
theorem Preserves.add {P Q : Whole S I} (hp : Preserves P) (hq : Preserves Q) :
    Preserves (P+Q) := fun s t => (hp s t).add (hq s t)

omit [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S] in
theorem Preserves.scale {P : Whole S I} (hp : Preserves P) (hx : 0 ≤ x) :
    Preserves (x • P) := fun s t => (hp s t).scale hx

omit [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S] in
theorem Preserves.sum {D : Type} [Fintype D] {P : D → Whole S I}
    (hp : ∀ d, Preserves (P d)) : Preserves (∑ d, P d) := by
  intro s t
  rw [block_sum]
  exact Choi.Good.sum (A := fun d (_ _ : Unit) => blockAt (P d) s t)
    univ fun d => hp d s t

def interaction (o : V → ℕ) (g u : ℝ) : Whole (Bits V) (Bits V) :=
  (∑ i : V, u • jump (id : Bits V → Bits V) (fun _ => Fold.occ i ⊗ₖ Fold.occ i)) +
    ∑ i : V, (g/2) • jump (Fold.flip i) (fun s => swapAt o s i ⊗ₖ swapAt o s i)

theorem interaction_pos (o : V → ℕ) (hg : 0 ≤ g) (hu : 0 ≤ u) :
    Preserves (interaction o g u) :=
  Preserves.add (Preserves.sum fun i : V => jump_pos (id : Bits V → Bits V) (fun _ => Fold.occ i) hu)
    (Preserves.sum fun i : V => jump_pos (Fold.flip i) (fun s => swapAt o s i) (show 0 ≤ g/2 by positivity))

theorem jump_wave (f : Bits V → Bits V) (A : Bits V → Mat V) (X : ArrayM V)
    (s : Bits V) (z : Electron V) :
    (jump f (fun s => A s ⊗ₖ A s) *ᵥ unpackM X) (s,z) =
      (A s * X (f s) * (A s)ᵀ) z.1 z.2 := by
  rw [jump_act]
  exact congrFun (Choi.action (A s) (A s) (X (f s))) z

end SpinSign

end Kondo
