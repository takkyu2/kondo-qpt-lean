module

public import Kondo.GridBoundFinal
public import Kondo.RouteFraction

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Window

open Kondo.Cubic DOS Real Routes CWalk
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ} {u w f : Cube m → ℝ}

theorem check_sites :
    cells.all (fun e => decide (e.2 ≤ 8045526 ∧ (e.2 ≤ 322786 ∨
      e.1 = (1,0,0) ∨ e.1 = (0,1,0) ∨ e.1 = (0,0,1)))) = true := by
  decide +kernel

attribute [local irreducible] atoms table cells

theorem single_site {p : Point} {z : Z} (hz : z ∈ Routes.box p)
    (hp : p = (1,0,0) ∨ p = (0,1,0) ∨ p = (0,0,1)) :
    ∃ a, castZ m z = delta a := by
  have he (i : Axis) (h : key p = Routes.E i) : ∃ a, castZ m z = delta a := by
    have ht := (box_iff p z).mp hz
    rw [h] at ht
    rcases ht i with hh|hh
    · refine ⟨(i,true),?_⟩
      rw [← cast_E]
      congr 1
      funext j
      by_cases hj : j=i
      · subst j; exact hh
      rcases ht j with hj'|hj'
      · exact hj'
      rw [hj']
      simp [Routes.E,hj]
    · refine ⟨(i,false),?_⟩
      funext j
      by_cases hj : j=i
      · subst j
        simp [castZ,hh,delta,Routes.E]
      rcases ht j with hj'|hj' <;> simp [castZ,hj',delta,Routes.E,hj]
  rcases hp with rfl|rfl|rfl
  · exact he 0 three_unit
  · apply he 1
    funext i
    fin_cases i <;> simp [key,Routes.E,v3]
  · apply he 2
    funext i
    fin_cases i <;> simp [key,Routes.E,v3]

theorem peak (hm : 8 ≤ m) (x : Cube m) :
    prob m x ≤ 0.1362 ∧ (prob m x ≤ 0.0055 ∨ ∃ a, x = delta a) := by
  by_cases hx : ∃ t ∈ atoms, castZ m t.2 = x
  · obtain ⟨t,ht,rfl⟩ := hx
    rw [prob,at_site hm ht]
    obtain ⟨he,hb⟩ := mem_atoms.mp ht
    obtain ⟨h1,h2⟩ := of_decide_eq_true ((List.all_eq_true.mp check_sites) t.1 he)
    constructor
    · have h : (t.1.2:ℝ) ≤ 8045526 := by exact_mod_cast h1
      linarith only [h]
    rcases h2 with h2|h2
    · left
      have h : (t.1.2:ℝ) ≤ 322786 := by exact_mod_cast h2
      linarith only [h]
    exact Or.inr (single_site hb h2)
  push Not at hx
  have hz : counts m x = 0 := sum_eq_zero fun t ht => ite_eq_right (hx t ht)
  norm_num [prob,hz]

end Window

end Kondo
