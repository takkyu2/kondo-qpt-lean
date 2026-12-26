module

public import Kondo.BitInter
public import Kondo.PhysWall

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold Clifford Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {J : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  (hw : Wall J η l r σ) (hp : bipartite J η)

/-- Site, spin and whether the first half uses a creation operator. -/
abbrev Label (V : Type) := V × Bool × Bool

def leg (o : V → ℕ) (j : Label V) : Op V :=
  if j.2.2 then (c o j.1 j.2.1)ᵀ else c o j.1 j.2.1

def lg (l : W → V) (j : Label W) : Label V := (l j.1,j.2.1,j.2.2)
def rg (r : W → V) (j : Label W) : Label V := (r j.1,j.2.1,!j.2.2)

omit [Fintype V] [Fintype W] in
theorem labels (h : Function.Bijective (Sum.elim l r)) :
    Function.Bijective (Sum.elim (lg l) (rg r)) := by
  let a := (Equiv.sumProdDistrib W W (Bool × Bool))
  let b := Equiv.prodCongr (Equiv.ofBijective _ h) (Equiv.refl (Bool × Bool))
  let c' : Equiv.Perm (Label W) :=
    ⟨fun j => (j.1,j.2.1,!j.2.2),fun j => (j.1,j.2.1,!j.2.2),
      fun j => by simp, fun j => by simp⟩
  let e := (Equiv.sumCongr (Equiv.refl (Label W)) c').trans (a.symm.trans b)
  have he : Sum.elim (lg l) (rg r) = e := by
    funext x
    cases x <;> rfl
  rw [he]
  exact e.bijective

def legSign (j : Label V) := sig j.2.1 * sig j.2.2

def strengths (w : V → ℝ) (j : Label V) : ℝ := legSign j * w j.1

def stepOp (o : V → ℕ) (A : Op V) (t : ℝ) (w : V → ℝ) :=
  transfer (ordering (Label V)) (-A) (leg o) t (strengths w)

def trStep (o : V → ℕ) (J : V → V → ℝ) (g u t : ℝ) (n : ℕ) (w : V → ℝ) :=
  trace ((stepOp o (H o J g u) t w)^n)

omit [Fintype V] [Fintype W] in
theorem strengths_l (l : W → V) (w : V → ℝ) :
    strengths w ∘ lg l = strengths (w ∘ l) := rfl

omit [Fintype V] [Fintype W] in
theorem strengths_r (r : W → V) (w : V → ℝ) :
    strengths w ∘ rg r = strengths (-(w ∘ r)) := by
  funext j
  cases hj : j.2.2 <;> simp [strengths,legSign,rg,hj,sig]

end Pulse

end Kondo
