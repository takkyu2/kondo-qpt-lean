module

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

theorem heat_fixed (hf : supported U f) (o : V → ℕ) (J : V → V → ℝ)
    (g u a b : ℝ) : Commute (M f)
      (b • 1 + a • H o J g u - a • zone g u U) := by
  rw [add_sub_assoc,← smul_sub]
  exact ((Commute.one_right _).smul_right _).add_right ((region_far hf _ _ _ _).smul_right _)

theorem local_cost (hf : supported U f) (o : V → ℕ) (J : V → V → ℝ)
    (g u a : ℝ) (ω : Op V →ₗ[ℝ] ℝ) :
    dirichlet (a • zone g u U) ω (M f) = a * dirichlet (H o J g u) ω (M f) := by
  have hh := comm_eq.mpr (region_far hf o J g u).symm.eq
  rw [comm,sub_mul,mul_sub] at hh
  have he : comm (zone g u U) (M f) = comm (H o J g u) (M f) := by
    unfold comm
    linear_combination (norm := abel) -hh
  rw [dirichlet,comm_smul,he,comm_smulR,map_smul,smul_eq_mul,dirichlet,mul_div_assoc]

end Probe

end Kondo
