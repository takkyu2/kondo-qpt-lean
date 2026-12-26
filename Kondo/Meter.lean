module

public import Kondo.Damage

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix NNReal
open MeasureTheory ProbabilityTheory Real

namespace Kondo

namespace Readout

variable {I : Type} [Fintype I] {V : Type} [Fintype V] {T : Type} [Fintype T]
  {η : V → ℝ} {K : V → V → ℝ}
  {F G : T → V → ℝ} {v : Config V → ℝ} {ω : Op V →ₗ[ℝ] ℝ}

def output (η : V → ℝ) (F G : T → V → ℝ) (i : V) : Op V :=
  ∑ k, G k i • M (fun j => F k j*η j)

def gain (K : V → V → ℝ) (η : V → ℝ) (F G : T → V → ℝ) : Op V :=
  ∑ i, ∑ j, K i j • ((output η F G i-output η F G j) *
    (η i • atSite i locZ - (1/((2:ℕ):ℝ):ℝ) • output η F G i))

theorem diag_out (η : V → ℝ) (F G : T → V → ℝ) (i : V) :
    output η F G i =
      diagonal (fun x => drive G (fun k => read F η k x) i) := by
  simp only [output,diag_M,← diagonal_smul,diag_sum,Pi.smul_apply,smul_eq_mul,
    drive,read]

theorem diag_gain (K : V → V → ℝ) (η : V → ℝ) (F G : T → V → ℝ) :
    diagonal (fun x => adjusted K η x (drive G (fun k => read F η k x))) =
      -gain K η F G := by
  simp only [gain,diag_out,diag_z,Nat.cast_ofNat,← diagonal_smul,diagonal_sub,
    diagonal_mul_diagonal,diag_sum,Pi.smul_apply,smul_eq_mul,diagonal_neg,adjusted]
  congr 1
  funext x
  simp only [← Finset.sum_neg_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem positive {A : Op V} (h : State ω) (ha : A.PosSemidef) : 0 ≤ ω A := by
  obtain ⟨X,hx,he⟩ := Mirror.sqrt_pos ha
  have hv := h.2.2 X
  rwa [Fold.real_pos_trans hx,he] at hv

end Readout

end Kondo
