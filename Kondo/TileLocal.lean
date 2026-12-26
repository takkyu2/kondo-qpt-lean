module

public import Kondo.TileLift

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

open Thermo

variable {V W D : Type} [Fintype V] [Fintype W] [Fintype D] {e : D × V ≃ W}
  {o p : V → ℕ} {J : V → V → ℝ} {η : V → ℝ} {A B : Op V}
  {g u h T : ℝ} {m n l : ℕ}

theorem site (e : D × V ≃ W) (d : D) (i : V) (A : Atom) :
    lift e d (atSite i A) = atSite (e (d,i)) A := by
  rw [lift_apply,← tensorOp_local (e (d,i)),← bundle_tensor e]
  congr 1
  funext a
  by_cases ha : a=d
  · subst a
    simp only [↓reduceIte,e.injective.eq_iff,Prod.mk.injEq,true_and,← tensorOp_local]
  simp [ha]

theorem lift_diagonal (e : D × V ≃ W) (d : D) (f : Config V → ℝ) :
    lift e d (diagonal f) = diagonal (fun x => f (divide e x d)) := by
  ext x y
  have he : (inject e d 1) x y = (1:Op W) x y :=
    congrArg (fun A : Op W => A x y) (map_one (lift e d))
  change inject e d (diagonal f) x y = _
  rw [inject_entry,show diagonal f = diagonal f * (1:Op V) by rw [mul_one],
    diagonal_mul, mul_assoc,← inject_entry,he]
  by_cases hh : x=y <;> simp [Matrix.one_apply,hh]

end Tiling

end Kondo
