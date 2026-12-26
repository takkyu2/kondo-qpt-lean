module

public import Kondo.ProbeTail
public import Kondo.ProbeZone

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

def approx (A : Op V) (o : V → ℕ) (a : ℝ) (n : ℕ) (v : V → ℝ) : Op V :=
  ∑ i, v i • trunc A o a n i

def nearby (J : V → V → ℝ) (n : ℕ) (R : Finset V) (v : V → ℝ) :=
  ∀ i, v i ≠ 0 → ball J i n ⊆ R

variable {v : V → ℝ}

theorem approx_fixed (p : Mild o J g u a) (h : nearby J n R v)
    (hf : supported U f) (hd : Disjoint U R) :
    Commute (M f) (approx (H o J g u) o a n v) := by
  refine Commute.sum_left _ _ _ fun j _ => Commute.sum_right _ _ _ fun i _ => ?_
  by_cases hi : v i = 0
  · rw [hi,zero_smul]; exact Commute.zero_right _
  by_cases hj : j ∈ U
  · exact ((trunc_local p (fun hm => disjoint_left.mp hd hj (h i hi hm))).smul_left _).smul_right _
  rw [hf j hj,zero_smul]
  exact Commute.zero_left _

theorem approx_cap (p : Mild o J g u a) (h : ∑ i, |v i| ≤ q) (n : ℕ) :
    Cap (approx (H o J g u) o a n v) (2*q) := by
  refine (Cap.sum univ fun i _ => (trunc_cap p i n).scale (v i)).mono ?_
  rw [← Finset.sum_mul,mul_comm]
  gcongr

theorem approx_tail (p : Mild o J g u a) (h : ∑ i, |v i| ≤ q) (n : ℕ) :
    Cap (approx (H o J g u) o a n v - plane (H o J g u) o a v)
      (2*(1/2:ℝ)^n*q) := by
  have hx := Cap.sum univ fun i _ => (tail_cap p i n).scale (v i)
  simp only [smul_sub,sum_sub_distrib,← Finset.sum_mul] at hx
  refine hx.mono ?_
  rw [mul_comm]
  gcongr

end Probe

end Kondo
