module

public import Kondo.RouteTally
public import Kondo.RouteMirror

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

abbrev Atom := Σ _ : Entry, Z
def box (p : Point) : Finset Z := Fintype.piFinset (fun a => {key p a,-key p a})
def table := cells.toFinset
def atoms : Finset Atom := table.sigma fun e => box e.1

theorem box_iff (p : Point) (z : Z) : z ∈ box p ↔ ∀ a, z a = key p a ∨ z a = -key p a := by
  simp [box,Fintype.mem_piFinset]

theorem pair_card (i : ℕ) : (#{(i:ℤ),-(i:ℤ)} : ℕ) = mult i := by
  by_cases hi : i=0
  · simp [hi,mult]
  have he : (i:ℤ) ≠ -i := by omega
  simp [mult,hi,he]

theorem box_card (p : Point) : (box p).card = faces p := by
  simp only [box,Fintype.card_piFinset,Fin.prod_univ_three,key,v3,
    cons_val_zero,cons_val_one,cons_val_two,pair_card,faces]
  exact congrArg (fun n => mult p.1*mult p.2.1*n) (pair_card p.2.2)

theorem facets {p : Point} {z : Z} (h : z ∈ box p) (a : Axis) : |z a| = key p a := by
  have hn : 0 ≤ key p a := by fin_cases a <;> simp [key,v3]
  rcases (box_iff _ _).mp h a with he|he <;> rw [he] <;> simp [abs_of_nonneg hn]

theorem reflects {p : Point} {z : Z} (h : z ∈ box p) (m : ℕ) :
    ∃ u, castZ m z = reflect u (address m p) := by
  refine ⟨fun a => decide (z a = -key p a),?_⟩
  funext a
  simp only [castZ,reflect,address,decide_eq_true_eq]
  split
  · next h => rw [h,Int.cast_neg]
  · next ht => rw [((box_iff _ _).mp h a).resolve_right ht]

theorem cells_unique : cells.Nodup := List.Nodup.of_map _ separate

theorem volume_weights :
    ∑ t ∈ atoms, t.1.2 = 59105652 := by
  rw [atoms,sum_sigma]
  simp only [sum_const,smul_eq_mul,box_card]
  rw [table,List.sum_toFinset _ cells_unique]
  exact tally.2

end Routes

end Kondo
