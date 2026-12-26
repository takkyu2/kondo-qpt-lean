module

public import Kondo.RouteMembership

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

variable {t t' : Atom}

theorem unique_entry {e f : Entry} (he : e ∈ cells) (hf : f ∈ cells) (h : e.1=f.1) : e=f := by
  exact List.inj_on_of_nodup_map separate he hf (congrArg number h)

theorem limits (ht : t ∈ atoms) : Inside 8 t.2 ∧ t.2 ≠ 0 := by
  obtain ⟨he,hb⟩ := mem_atoms.mp ht
  have hr := checks he
  have hh := facets hb
  constructor
  · intro a
    rw [hh]
    fin_cases a <;> simp [key,v3] <;> omega
  intro he'
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  simp [he',key,v3] at h0 h1 h2
  omega

theorem distinct (ht : t ∈ atoms) (ht' : t' ∈ atoms) (he : t.2 = t'.2) : t=t' := by
  obtain ⟨ha,hb⟩ := mem_atoms.mp ht
  obtain ⟨hc,hd⟩ := mem_atoms.mp ht'
  have hh (a : Axis) : key t.1.1 a = key t'.1.1 a := by
    rw [← facets hb,← facets hd,he]
  have h1 : t.1.1 = t'.1.1 := by
    have hu := hh 0
    have hv := hh 1
    have hw := hh 2
    simp [key,v3] at hu hv hw
    exact Prod.ext hu (Prod.ext hv hw)
  exact Sigma.ext (unique_entry ha hc h1)
    (heq_of_eq he)

theorem cast_injective (hm : 8 ≤ m) (ht : t ∈ atoms) (ht' : t' ∈ atoms)
    (he : castZ m t.2 = castZ m t'.2) : t=t' := by
  apply distinct ht ht'
  rw [← sub_eq_zero,← cast_zero_iff (m:=m),cast_sub,he,sub_self]
  intro a
  have h1 := abs_le.mp ((limits ht).1 a)
  have h2 := abs_le.mp ((limits ht').1 a)
  rw [Pi.sub_apply,abs_lt]
  omega

end Routes

end Kondo
