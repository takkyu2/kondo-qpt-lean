module

public import Kondo.ProbePacking
public import Kondo.ProbeApprox

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Probe

open Kondo.Flow Polymer

variable {V I : Type} [Fintype V] {A B C D S X P H' : Op V}
  {a b t d k q : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

open Growth
variable {o : V → ℕ} {J : V → V → ℝ} {η f : V → ℝ} {i j : V}
  {g u δ : ℝ} {n m : ℕ} {R U : Finset V}

open Pulse

def enlarged (J : V → V → ℝ) (U : Finset V) (n : ℕ) :=
  U ∪ U.biUnion (fun i => ball J i n)

theorem area (p : Mild o J g u a) (hU : (U.card:ℝ) ≤ k) (n : ℕ) :
    ((enlarged J U n).card:ℝ) ≤ k*(1+4^n) := by
  have he : (U.biUnion (fun i => ball J i n)).card ≤ U.card * 4^n := by
    apply card_biUnion_le_card_mul
    exact fun i _ => by exact_mod_cast ball_size p.unit p.row i n
  have ht := (card_union_le U _).trans (Nat.add_le_add_left he U.card)
  unfold enlarged
  refine le_trans (Nat.cast_le.mpr ht) ?_
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_one (U.card:ℝ)]
  nlinarith only [hU,mul_le_mul_of_nonneg_right hU (by positivity : 0 ≤ (4:ℝ)^n)]

theorem reach_move (π : Motion J) (hπ : ∀ i, π.sign i = 1) (n : ℕ) (i j : V) :
    (reach J ^ n) (π.site i) (π.site j) = (reach J ^ n) i j := by
  induction n generalizing i j with
  | zero => simp [Matrix.one_apply,π.site.injective.eq_iff]
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp π.site]
    simp only [ih]
    simp only [reach,of_apply,π.site.injective.eq_iff,π.hop,hπ,mul_one]

theorem expanded (π : Motion J) (hπ : ∀ i, π.sign i = 1) (hf : supported U f) (n : ℕ) :
    nearby J n ((enlarged J U n).image π.site) (f ∘ π.site.symm) := by
  intro x hx y hy
  obtain ⟨i,rfl⟩ := π.site.surjective x
  obtain ⟨j,rfl⟩ := π.site.surjective y
  have hi : i ∈ U := by
    by_contra hn
    simp [hf i hn] at hx
  have hj : j ∈ ball J i n := by
    simpa only [ball,mem_filter,mem_univ,true_and,reach_move π hπ] using hy
  exact mem_image_of_mem _ (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hj⟩))

end Probe

end Kondo
