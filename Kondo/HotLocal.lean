module

public import Kondo.HotLoad

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Hot

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X Y B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m n : ℕ}
  {S R : Finset V} {i j : V}

open Growth

def GradedOn (o : V → ℕ) (S : Finset V) (p : Bool) (X : Op V) : Prop :=
  ∀ j ∉ S, ∀ q C, Graded q C →
    X * place o j q C = signBit (p && q) • (place o j q C * X)

variable {p : Bool} {C : Atom}

theorem on_site (ho : Function.Injective o) (hc : Graded p C) (hi : i ∈ S) :
    GradedOn o S p (place o i p C) :=
  fun _ hj _ _ hd => place_swap o ho (ne_of_mem_of_not_mem hi hj) hc hd

theorem GradedOn.comm (hx : GradedOn o S p X) (hb : Inside o R B) :
    GradedOn o (S ∪ R) p (Kondo.comm B X) := by
  intro j hj q D hd
  obtain ⟨h1,h2⟩ := not_or.mp (mt mem_union.mpr hj)
  rw [Kondo.comm,sub_mul,mul_sub,smul_sub,mul_assoc,hx j h1 q D hd,mul_smul_comm,
    ← mul_assoc B,hb j h2 q D hd,mul_assoc,mul_assoc X,hb j h2 q D hd,
    ← mul_assoc X,hx j h1 q D hd,smul_mul_assoc,mul_assoc]

theorem GradedOn.paired (hx : GradedOn o S p X) (hy : GradedOn o R p Y) :
    Inside o (S ∪ R) (X*Y) := by
  intro j hj q D hd
  obtain ⟨h1,h2⟩ := not_or.mp (mt mem_union.mpr hj)
  rw [mul_assoc,hy j h2 q D hd,mul_smul_comm,← mul_assoc,hx j h1 q D hd,
    smul_mul_assoc,smul_smul,sign_square,one_smul,mul_assoc]

theorem term_confined (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (x : V × V) :
    Confined o (ends x) (term o J g u x) := by
  intro R hr Z hz
  apply Commute.add_left
  · exact (Confined.bond_term o x.1 x.2 R hr Z hz).smul_left _
  split
  · exact Confined.put (even_graded (vertex_even g u)) (mem_insert_self _ _) R hr Z hz
  · exact Commute.zero_left _

end Hot

end Kondo
