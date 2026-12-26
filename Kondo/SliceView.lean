module

public import Kondo.SliceCap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {V : Type} [Fintype V] {F : ℝ → Op V} {X Y D : Op V} {t a d : ℝ}

def view (b : Bool) (M : Op V) : Op V := if b then Mᵀ else M

omit [Fintype V] in
@[simp] theorem view_zero (b : Bool) : view b (0 : Op V) = 0 := by cases b <;> simp [view]

theorem view_deriv (b : Bool) (h : HasDerivAt F (t • D) a) :
    HasDerivAt (fun x => view b (F x)) (t • view b D) a := by
  cases b
  · exact h
  have hh := (dag V).hasFDerivAt.comp_hasDerivAt a h
  change HasDerivAt (fun x => (F x)ᵀ) (t • Dᵀ) a
  rw [← transpose_smul]
  exact hh

theorem anti_deriv (X : Op V) (h : HasDerivAt F (t • D) a) :
    HasDerivAt (fun x => anti X (F x)) (t • anti X D) a := by
  have hh := (h.const_mul X).add (h.mul_const X)
  rw [mul_smul_comm,smul_mul_assoc,← smul_add] at hh
  exact hh

theorem commuted_cap {G : ℝ → Op V} (hD : ∀ s, HasDerivAt F (t • (G s : Op V)) s) (h0 : F 1 = 0)
    (ha : a ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, Cap (anti X (G s)) d) :
    Cap (anti X (F a)) ((1-a)*(|t| *d)) := by
  apply strip_linear (fun s => anti_deriv X (hD s)) (by simp [anti,h0]) _ ha
  exact fun s hs => (h s hs).scale _

end Pulse

end Kondo
