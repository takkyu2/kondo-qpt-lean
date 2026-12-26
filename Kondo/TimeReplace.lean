module

public import Kondo.TimeMap
public import Kondo.TimeEven

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Pulse Kondo.Flow MeasureTheory

variable {T : Type} [DecidableEq T] {o : T → ℕ} {S R : Finset T} {i : T}
variable {V : Type} [Fintype V] {C D : T → ℝ → Op V} {X : Op V}

variable {W : Type} [Fintype W]

theorem ordered_replace (o : T → ℕ) (hi : i ∈ S) (hc : ∀ j, Continuous (C j))
    {B : W → ℝ → Op V} (hb : ∀ d, Continuous (B d)) (s : ℝ) :
    (∑ d, ordered o (Function.update C i (B d)) S s) =
      ordered o (Function.update C i (fun r => ∑ d, B d r)) S s := by
  symm
  refine ordered_sum (i := i) o univ (fun d => Function.update C i (B d))
    ?_ ?_ hi ?_ ?_ s
  · intro j
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      exact continuous_finsetSum _ fun d _ => hb d
    · rw [Function.update_of_ne h]; exact hc j
  · intro d j
    by_cases h : j = i
    · subst j; rw [Function.update_self]; exact hb d
    · rw [Function.update_of_ne h]; exact hc j
  · intro d _ j _ h
    simp [Function.update_of_ne h]
  · intro x
    simp

theorem mixed_replace (o : T → ℕ) (hi : i ∈ S)
    (hc : ∀ j, Continuous (C j)) (hd : ∀ j, Continuous (D j))
    {B : W → ℝ → Op V} (hb : ∀ d, Continuous (B d)) :
    (∑ d : W × W, mixedTerm o (Function.update C i (B d.1)) (Function.update D i (B d.2)) S) =
      mixedTerm o (Function.update C i (fun r => ∑ d, B d r))
        (Function.update D i (fun r => ∑ d, B d r)) S := by
  rw [Fintype.sum_prod_type]
  unfold mixedTerm
  rw [← ordered_replace o hi hc hb,← ordered_replace o hi hd hb,transpose_sum,Finset.sum_mul]
  simp only [Finset.mul_sum]

end Polymer

end Kondo
