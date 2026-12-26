module

public import Kondo.HotMix
public import Kondo.HotLocal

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

theorem GradedOn.mul_inside {p : Bool} (hx : GradedOn o S p X) (hy : Inside o S Y) :
    GradedOn o S p (X*Y) := by
  intro j hj q C hc
  rw [mul_assoc,hy j hj q C hc,← mul_assoc,hx j hj q C hc,smul_mul_assoc,mul_assoc]

theorem U_local (o : V → ℕ) (i : V) (k : Keys) :
    ∃ C, Graded (bit k.1) C ∧ U o i k = place o i (bit k.1) C :=
  step_local _ _ _ _

theorem U_ortho (o : V → ℕ) (i : V) (k : Keys) : U o i k * (U o i k)ᵀ = 1 :=
  step_id _ _ _ _

theorem inside_step (ho : Function.Injective o) (hx : Inside o S X) (hi : i ∈ S) (k : Keys) :
    Inside o S ((U o i k)ᵀ * X * U o i k) := by
  obtain ⟨C,hc,he⟩ := U_local o i k
  rw [he,place_trans]
  simpa only [union_idempotent] using
    ((on_site ho hc.transpose hi).mul_inside hx).paired (on_site ho hc hi)

def lump (o : V → ℕ) (i : V) (X : Op V) :=
  ∑ k, (U o i k)ᵀ * X * U o i k

theorem lump_inside (ho : Function.Injective o) (hx : Inside o S X) (hi : i ∈ S) :
    Inside o (S.erase i) (lump o i X) := by
  intro j hj p C hc
  by_cases he : j = i
  · subst j
    rw [lump,mix,smul_mul_assoc,mul_smul_comm,reduced_comm o i X hc]
  have hn : j ∉ S := fun h => hj (mem_erase.mpr ⟨he,h⟩)
  rw [lump,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun k _ => inside_step ho hx hi k j hn p C hc

theorem lump_cap {a : ℝ} (hx : Cap X a) (o : V → ℕ) (i : V) :
    Cap (lump o i X) ((Fintype.card Keys : ℝ)*a) := by
  have ht (k : Keys) (_ : k ∈ univ) : Cap ((U o i k)ᵀ * X * U o i k) a := by
    have hh := Cap.ortho (mul_eq_one_comm.mp (U_ortho o i k))
    simpa only [one_mul,mul_one] using (hh.tr.mul hx).mul hh
  simpa only [sum_const,nsmul_eq_mul,card_univ,lump] using Cap.sum univ ht

end Hot

end Kondo
