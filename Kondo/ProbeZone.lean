module

public import Kondo.ShieldRim
public import Kondo.ProbeTax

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

def zone (g u : ℝ) (U : Finset V) : Op V := ∑ i ∈ U, atSite i (vertex g u)

def supported (U : Finset V) (f : V → ℝ) := ∀ i ∉ U, f i = 0

theorem region_cap (p : Mild o J g u a) (U : Finset V) :
    Cap (zone g u U) U.card := by
  have hh (i : V) (_ : i ∈ U) := (cap_vertex i p.g0 p.u0).mono p.onsite
  simpa only [zone,sum_const,nsmul_eq_mul,mul_one] using Cap.sum U hh

theorem region_comm (hf : supported U f) (hd : Disjoint U R) (g u : ℝ) :
    Commute (M f) (zone g u R) := by
  refine Commute.sum_right _ _ _ fun i hi => ?_
  exact comm_eq.mp (by rw [comm_M_local,hf i (disjoint_right.mp hd hi),zero_smul])

theorem region_far (hf : supported U f) (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) :
    Commute (M f) (H o J g u - zone g u U) := by
  have hc : Commute (M f) (kinetic o J) := by
    exact Commute.sum_left _ _ _ fun i _ => (Commute.smul_left (z_kinetic o J i) _)
  have hs : H o J g u - zone g u U = kinetic o J + zone g u (univ \ U) := by
    change kinetic o J + (∑ i, atSite i (vertex g u)) - _ = _
    rw [add_sub_assoc,zone,zone, sum_sdiff_eq_sub (subset_univ U)]
  rw [hs]
  exact hc.add_right (region_comm hf (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx) _ _)

end Probe

end Kondo
