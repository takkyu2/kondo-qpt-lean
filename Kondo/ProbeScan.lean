module

public import Kondo.ProbeSingle
public import Kondo.Outcomes

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace FilterSpin

open Thermo MeasureTheory

variable {V : Type} [Fintype V] {I : Type} [Fintype I]
  {A B X Y : Op V} {ω : Op V →ₗ[ℝ] ℝ} {a : Config V → ℝ}
  {q : Config V → ℝ → ℝ} {c d r s t T : ℝ}

open Readout

omit [Fintype I] [Fintype V] in
theorem wash_trans (hA : Aᵀ = A) (a : I → Config V → ℝ) (S : Finset I) :
    (wash a S A)ᵀ = wash a S A := by
  induction S using Finset.induction_on with
  | empty =>
    have he : wash a ∅ A = A := by ext; simp [wash_entry]
    rwa [he]
  | @insert i S hi ih =>
    rw [wash_next a hi,mask_trans ih]

variable {P : Config V → (I → ℝ) → ℝ} {b : I → ℝ}

omit [Fintype I] in
theorem scan (hA : Aᵀ = A) (ht : 0 < T) (a : I → Config V → ℝ) (hq : Quad P b)
    (hp : ∀ y, r ≤ free (A + diagonal (fun i => P i y)) T)
    (S : Finset I) (y : I → ℝ) :
    r ≤ free (wash a S A + diagonal (fun i =>
      P i (shifted a S i y) + ∑ k ∈ S, (b k + T/2*(a k i)^2))) T := by
  induction S using Finset.induction_on generalizing y with
  | empty =>
    have hw : wash a ∅ A = A := by ext; simp [wash_entry]
    have he (i : Config V) : shifted a ∅ i y = y := by funext j; simp [shifted]
    simpa [hw,he] using hp y
  | @insert k S hk ih =>
    let Q := fun i t => P i (Function.update (shifted a S i y) k t) +
      ∑ j ∈ S, (b j + T/2*(a j i)^2)
    have hs (t : ℝ) : r ≤ free (wash a S A + diagonal (fun i => Q i t)) T := by
      simpa only [Q,mix_coord a S _ k y t hk] using ih (Function.update y k t)
    have hv (i : Config V) : ∃ u v, ∀ t, Q i t = u+v*t+b k*t^2 := by
      obtain ⟨u,v,hu⟩ := hq i (shifted a S i y) k
      refine ⟨u+∑ j ∈ S, (b j+T/2*(a j i)^2),v,fun t => ?_⟩
      dsimp only [Q]
      rw [hu]
      abel
    have hh := single (wash_trans hA a S) ht (a k) hv hs
    rw [outcome] at hh
    rw [wash_next a hk]
    convert hh using 3
    congr 1
    funext i
    simp only [Q,mix_add,sum_insert hk]
    ring

theorem full (hA : Aᵀ = A) (ht : 0 < T) (a : I → Config V → ℝ) (hq : Quad P b)
    (hp : ∀ y, r ≤ free (A + diagonal (fun i => P i y)) T) :
    r ≤ free (wash a univ A + diagonal (fun i =>
      P i (fun k => a k i) + ∑ k, (b k + T/2*(a k i)^2))) T := by
  have he (i : Config V) : shifted a univ i 0 = fun k => a k i := by funext j; simp [shifted]
  simpa [he] using scan hA ht a hq hp univ 0

end FilterSpin

end Kondo
