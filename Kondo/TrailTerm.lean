module

public import Kondo.ConeAnti
public import Kondo.ConeSeries

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

/-- A diagonal pair contributes the on-site term. Each orientation of a
genuine bond contributes half the Hermitian hopping term. -/
def term (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (x : V × V) :=
  (J x.1 x.2/2) • bond o x.1 x.2 + if x.1 = x.2 then atSite x.1 (vertex g u) else 0

def load (J : V → V → ℝ) (x : V × V) : ℝ := |J x.1 x.2| + if x.1 = x.2 then 1 else 0

def ends (x : V × V) : Finset V := {x.1,x.2}

omit [Fintype V] in
theorem load_nn (J : V → V → ℝ) (x : V × V) : 0 ≤ load J x := by
  unfold load
  split <;> positivity

theorem terms (o : V → ℕ) (h : ∀ i j, J i j = J j i) (g u : ℝ) :
    ∑ x, term o J g u x = H o J g u := by
  rw [Fintype.sum_prod_type,H,kinetic_bond _ h]
  simp [term,sum_add_distrib,vertex]

theorem term_inside (ho : Function.Injective o) (J : V → V → ℝ) (g u : ℝ) (x : V × V) :
    Inside o (ends x) (term o J g u x) := by
  apply ((inside_bond ho x.1 x.2).smul _).add
  split
  · exact Inside.site ho (vertex_even _ _) (mem_insert_self _ _)
  · intro k _ p B _
    simp

theorem term_cap (ho : Function.Injective o) (hj : ∀ i, J i i = 0)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (h : 3*g/4+u/2 ≤ 1) (x : V × V) :
    Cap (term o J g u x) (load J x) := by
  rcases x with ⟨i,j⟩
  by_cases he : i = j
  · subst j
    simpa [term,load,hj] using (cap_vertex i hg hu).mono h
  · simpa [term,load,he,abs_div] using (cap_bond ho he).scale (J i j/2)

theorem comm_zero (x : V × V) (h : ∀ j ∈ ends x, apart o j X) (J : V → V → ℝ) (g u : ℝ) :
    comm (term o J g u x) X = 0 := by
  have hi := h x.1 (by simp [ends])
  have hj := h x.2 (by simp [ends])
  rw [comm,sub_eq_zero]
  simp only [term,bond,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hi.link_comm hj,
    hj.link_comm hi]
  split
  · rw [hi.site_comm]
  · simp

end Growth

end Kondo
