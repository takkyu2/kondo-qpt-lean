module

public import Kondo.RouteInject
public import Kondo.RouteMass
public import Kondo.CWalkBound

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
attribute [local irreducible] atoms table cells
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

open Kondo.Cubic

theorem absent (hm : 8 ≤ m) {t : Atom} (ht : t ∈ atoms) : castZ m t.2 ≠ 0 := by
  rw [Ne,cast_zero_iff (by
    intro a
    have he := (limits ht).1 a
    omega)]
  exact (limits ht).2

theorem counts_zero (hm : 8 ≤ m) : counts m 0 = 0 :=
  sum_eq_zero fun _ ht => ite_eq_right (absent hm ht)

theorem prob_zero (hm : 8 ≤ m) : prob m 0 = 0 := by rw [prob,counts_zero hm,zero_div]

theorem at_site (hm : 8 ≤ m) {t : Atom} (ht : t ∈ atoms) :
    counts m (castZ m t.2) = (t.1.2 : ℝ) := by
  rw [counts,sum_eq_single_of_mem t ht,ite_eq_left rfl]
  exact fun b hb h => ite_eq_right (fun he => h (cast_injective hm hb ht he))

theorem covered (h : CWalk.Size m d) (x : Cube m) :
    0.059105652 * prob m x ≤ kernel m d x := by
  by_cases hx : ∃ t ∈ atoms, castZ m t.2 = x
  · obtain ⟨t,ht,rfl⟩ := hx
    rw [prob,at_site (by have := h.box; omega) ht]
    obtain ⟨he,hb⟩ := mem_atoms.mp ht
    obtain ⟨u,hu⟩ := reflects hb m
    rw [hu,symmetry h.pos]
    linarith only [cells_sound t.1 he h]
  push Not at hx
  have hz : counts m x = 0 := sum_eq_zero fun t ht => ite_eq_right (hx t ht)
  rw [prob,hz,zero_div,mul_zero]
  exact kernel_nonneg m h.pos x

end Routes

end Kondo
