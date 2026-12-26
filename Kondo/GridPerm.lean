module

public import Kondo.GridEstimate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

open Routes
attribute [local irreducible] atoms table cells

def rotate12 (e : Entry) : Entry := ((e.1.2.1,e.1.1,e.1.2.2),e.2)
def rotate23 (e : Entry) : Entry := ((e.1.1,e.1.2.2,e.1.2.1),e.2)

theorem images_closed (e t : Entry) (ht : t ∈ images e) :
    rotate12 t ∈ images e ∧ rotate23 t ∈ images e := by
  obtain ⟨⟨a,b,c⟩,v⟩ := e
  simp only [images] at *
  split_ifs at * <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  · subst t
    simp_all [rotate12,rotate23]
  · rcases ht with rfl|rfl|rfl <;> simp_all [rotate12,rotate23]
  · rcases ht with rfl|rfl|rfl <;> simp_all [rotate12,rotate23]
  · rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rotate12,rotate23]

theorem table_closed (e : Entry) (he : e ∈ table) : rotate12 e ∈ table ∧ rotate23 e ∈ table := by
  simp only [table,cells,List.mem_toFinset,List.mem_flatMap] at *
  obtain ⟨t,ht,he⟩ := he
  exact ⟨⟨t,ht,(images_closed t e he).1⟩,⟨t,ht,(images_closed t e he).2⟩⟩

theorem profile_flip (i j l : ℕ) :
    profile (point i j l) = profile (point j i l) := by
  unfold profile
  congr 1
  refine sum_nbij' rotate12 rotate12 (fun e he => (table_closed _ he).1)
    (fun e he => (table_closed _ he).1) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro e _
  simp [rotate12,faces,point,shape]
  ring

theorem profile_turn (i j l : ℕ) :
    profile (point i j l) = profile (point i l j) := by
  unfold profile
  congr 1
  refine sum_nbij' rotate23 rotate23 (fun e he => (table_closed _ he).2)
    (fun e he => (table_closed _ he).2) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro e _
  simp [rotate23,faces,point,shape]
  ring

end Grid

end Kondo
