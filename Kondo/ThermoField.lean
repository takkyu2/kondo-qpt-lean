module

public import Kondo.ThermoMap
public import Kondo.SwapMirror

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Thermo

open Choi Mirror

variable {V W D I : Type} [Fintype V] [Fintype W] [Fintype D] [Fintype I] [DecidableEq I]
  {l r : W → V} (h : Function.Bijective (Sum.elim l r))
  {J K : V → V → ℝ} {η f a b : V → ℝ} {σ : W → ℝ} {Z : Atom}
  {A B X Y : Op V} {c d t T : ℝ}

def halves (f : V → ℝ) (x : Bool) : W → ℝ := if x then f ∘ r else f ∘ l

def joined (f : V → ℝ) (a b : Bool) :=
  glue h (halves (l := l) (r := r) f a) (halves (l := l) (r := r) f b)

omit [Fintype V] [Fintype W] in
theorem join_eq (f g : V → ℝ) (x y : Bool) (hl : ∀ i, g (l i) = halves (l := l) (r := r) f x i)
    (hr : ∀ i, g (r i) = halves (l := l) (r := r) f y i) :
    joined h f x y = g := by
  funext i
  obtain ⟨i,rfl⟩ := h.2 i
  cases i <;> simp [joined,hl,hr]

omit [Fintype V] [Fintype W] in
theorem join_id (f : V → ℝ) : joined h f false true = f :=
  join_eq h f f false true (fun _ => rfl) (fun _ => rfl)

omit [Fintype V] [Fintype W] in
theorem join_both (hf : duplicate l r f a b) :
    joined h f false false = a ∧ joined h f true true = b :=
  ⟨join_eq h _ _ _ _ hf.1 hf.2.1,join_eq h _ _ _ _ hf.2.2.1 hf.2.2.2⟩

omit [Fintype V] [Fintype W] in
theorem join_zero (x y : Bool) : joined h 0 x y = 0 := by
  apply join_eq
  · cases x <;> exact fun _ => rfl
  cases y <;> exact fun _ => rfl

end Thermo

end Kondo
