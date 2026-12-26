module

public import Kondo.JointBands
public import Kondo.JointSum

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Joint

open Real

variable {V : Type} [Fintype V] [DecidableEq V] {A B X Z : Matrix V V ℝ}
  {a b x v : V → ℝ} {c t r : ℝ} {i j : V}

open Diffusion Readout
variable {K U : V → V → ℝ} {T : Matrix V V ℝ} {e τ η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {n : ℕ} {q d g : ℝ}

theorem lifted (h : Regular K (value K)) (he : Bands K T U e τ) (hw : State ω)
    (η : V → ℝ) (n : ℕ) :
    corr T K η ω n =
      (∑ i, ((1-e i/value K)^2 * τ i^n) * Readout.mass η ω (U i))/Fintype.card V := by
  rw [collect he.1 (weights h he n) η hw,corr,monitor,← Matrix.mul_assoc,trace_mul_comm _
    (Diffusion.normal K (value K))]
  simp only [Matrix.mul_assoc]

def defect (A D q y t : ℝ) (n : ℕ) :=
  max 0 (Infra.low q (y/D) - (1-y/A)^2*t^n)

theorem loss (h : Regular K (value K)) (he : Bands K T U e τ)
    (hw : State ω) (hp : ∀ i, η i*η i=1) (hn : 0 < (Fintype.card V:ℝ))
    (hd : ∀ i, defect (value K) d q (e i) (τ i) n ≤ r) :
    Infra.bottom U e η ω d q ≤ corr T K η ω n + r/4 := by
  rw [Infra.bottom,lifted h he hw]
  have hh := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (hd i)) (Readout.mass_nn hw η (U i))
  simp only [sub_mul,sum_sub_distrib,← Finset.mul_sum,he.1.parseval hw hp] at hh
  field_simp
  linarith only [hh]

end Joint

end Kondo
