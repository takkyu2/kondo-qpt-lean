module

public import Kondo.KronHeat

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

def Split (F : D → D → Duo I) :=
  ∃ (G : D → D → Duo I) (A : D → Matrix I I ℝ), Good G ∧
    ∀ a b, F a b = G a b + drift (A a) (A b)

variable {F G : D → D → Duo I}

omit [Fintype D] [Fintype I] in
theorem Split.add (hf : Split F) (hg : Split G) :
    Split (fun a b => F a b + G a b) := by
  obtain ⟨U,A,hu,he⟩ := hf
  obtain ⟨V,B,hv,hi⟩ := hg
  refine ⟨_,fun a => A a + B a,hu.add hv,fun a b => ?_⟩
  simp only [he,hi,drift,add_kronecker,kronecker_add]
  abel

omit [Fintype D] [Fintype I] in
theorem Split.scale (hf : Split F) (hc : 0 ≤ c) :
    Split (fun a b => c • F a b) := by
  obtain ⟨U,A,hu,he⟩ := hf
  refine ⟨_,fun a => c • A a,hu.scale hc,fun a b => ?_⟩
  simp only [he,drift,smul_add,smul_kronecker,kronecker_smul]

theorem Split.positive (hf : Split F) : Good (fun a b => exp (F a b)) := by
  obtain ⟨U,A,hu,he⟩ := hf
  simp only [he]
  exact drift_exp hu A

end Thermo

end Kondo
