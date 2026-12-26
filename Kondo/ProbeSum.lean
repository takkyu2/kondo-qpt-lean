module

public import Kondo.ProbeApprox
public import Kondo.QuadSlab
public import Kondo.ProbeReward
public import Kondo.ProbeConflict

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
variable {s : Finset I} {L R' : I → Finset V} {v z : I → V → ℝ}

def test (A : Op V) (o : V → ℕ) (a : ℝ) (ω : Op V →ₗ[ℝ] ℝ) (v z : V → ℝ) :=
  2*ω (plane A o a v*M z) - a*dirichlet A ω (M z)

theorem total_net (p : Mild o J g u a) (ht : 0 ≤ t) (htk : t*k ≤ 1)
    (hk : ∀ i, ∑ j, |z i j| ≤ k) (hq : ∀ i, ∑ j, |v i j| ≤ q)
    (hu : ∀ i, supported (L i) (z i)) (hd : ∀ i, ((L i).card:ℝ) ≤ d)
    (hv : ∀ i, nearby J n (R' i) (v i))
    (h1 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (L i) (L j) ∧ Disjoint (L i) (R' j))
    (hω : State ω) (b : ℝ)
    (hw : ∀ w, Below (signed (fun i => t • approx (H o J g u) o a n (v i)) s w)
      (b • 1 + a • H o J g u)) :
    (∑ i ∈ s, t^2 * test (H o J g u) o a ω (v i) (z i)) ≤ b + a*ω (H o J g u) +
      s.card * overhead t k (2*q) d (2*(1/2:ℝ)^n*q) := by
  let G := fun i => device (z i) t ht ((mul_le_mul_of_nonneg_left (hk i) ht).trans htk)
  let A := b • (1 : Op V) + a • H o J g u
  let F := fun i => t • approx (H o J g u) o a n (v i)
  have hp (i) (hi : i ∈ s) (j) (hj : j ∈ s) (h : i ≠ j) :
      (G i).fixes (F j) ∧ (G i).fixes ((G j).net A (F j)) :=
    separated (hu j) (hu i) (h1 i hi j hj h).1
      (approx_fixed p (hv j) (hu i) (h1 i hi j hj h).2) _ _ _ _ _ _
  have he := integrate hp hw hω
  have he' (i : I) : t^2 * test (H o J g u) o a ω (v i) (z i) ≤
      ω ((G i).net A (F i)) + overhead t k (2*q) d (2*(1/2:ℝ)^n*q) :=
    reward p (hk i) htk (hu i) (hd i) (approx_cap p (hq i) n) (approx_tail p (hq i) n)
      (plane_symm o (H_trans _ _ _ _ p.sym) p.pos _) hω b
  refine (sum_le_sum (s := s) fun i _ => he' i).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add_left
  simpa only [A,map_add,map_smul,smul_eq_mul,hω.1,mul_one] using he

end Probe

end Kondo
