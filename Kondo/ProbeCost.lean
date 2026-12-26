module

public import Kondo.ProbePoint
public import Kondo.ProbeIntegral

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace FilterSpin

open Thermo MeasureTheory

variable {V : Type} [Fintype V] {I : Type} [Fintype I]
  {A B X Y : Op V} {ω : Op V →ₗ[ℝ] ℝ} {a : Config V → ℝ}
  {q : Config V → ℝ → ℝ} {c d r s t T : ℝ}

open Readout

def outcome (A : Op V) (a : Config V → ℝ) (q : Config V → ℝ → ℝ)
    (c T : ℝ) :=
  mask a A + diagonal (fun i => q i (a i) + c + T/2*(a i)^2)

theorem expect_cost (A : Op V) (a : Config V → ℝ)
    (hq : ∀ i, ∃ b d, ∀ t, q i t = b+d*t+c*t^2) (T : ℝ) (ω : Op V →ₗ[ℝ] ℝ) :
    Expected (fun t => ω (probe a t (A + diagonal (fun i => q i t) + T • correction a t)))
      (ω (outcome A a q c T)) := by
  let Q := fun i t => q i t + T*(a i*t-(a i)^2/2)
  have hh (i : Config V) : ∃ b d, ∀ t, Q i t = b+d*t+c*t^2 := by
    obtain ⟨b,d,hb⟩ := hq i
    refine ⟨b-T*(a i)^2/2,d+T*a i,fun t => ?_⟩
    dsimp only [Q]
    rw [hb]
    ring
  have he (t : ℝ) :
      A + diagonal (fun i => q i t) + T • correction a t = A + diagonal (fun i => Q i t) := by
    rw [add_assoc,correction,← diagonal_smul,← diagonal_add]
    rfl
  have hs : outcome A a q c T = mask a A + diagonal (fun i => Q i (a i)+c) := by
    rw [outcome]
    congr 1
    apply congrArg diagonal
    funext i
    dsimp only [Q]
    ring
  simp only [hs,he]
  exact Expected.matrix (P := fun t => probe a t (A+diagonal (fun i => Q i t)))
    (probe_sum a A hh) ω

omit [Fintype V] in
theorem mask_trans (hA : Aᵀ = A) (a : Config V → ℝ) : (mask a A)ᵀ = mask a A := by
  ext i j
  have hx : A j i = A i j := congrArg (fun X : Op V => X i j) hA
  simp only [mask,transpose_apply,of_apply,hx,overlap,sub_sq_comm (a j) (a i)]

theorem outcome_trans (hA : Aᵀ = A) (a : Config V → ℝ) (q : Config V → ℝ → ℝ) (c T : ℝ) :
    (outcome A a q c T)ᵀ = outcome A a q c T := by
  rw [outcome,transpose_add,diagonal_transpose,mask_trans hA]

end FilterSpin

end Kondo
