module

public import Kondo.Pointer

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix NNReal
open MeasureTheory ProbabilityTheory Real

namespace Kondo

namespace Readout

variable {I T : Type} [Fintype I] [Fintype T]

variable {A : Matrix I I ℝ} {q : I → ℝ → ℝ} {c : ℝ}

def probe (a : I → ℝ) (t : ℝ) (M : Matrix I I ℝ) :=
  Matrix.of fun i j => amp (a i) t * amp (a j) t * M i j

theorem probe_pos (a : I → ℝ) (t : ℝ) (h : A.PosSemidef) :
    (probe a t A).PosSemidef := by
  convert Fold.transport_pos h (diagonal (fun i => amp (a i) t)) using 1
  ext i j
  simp only [probe,of_apply,diagonal_transpose,diagonal_mul,mul_diagonal]
  ring

def mask (a : I → ℝ) (A : Matrix I I ℝ) :=
  Matrix.of fun i j => overlap (a i) (a j) * A i j

omit [Fintype I] in
theorem probe_sum [DecidableEq I] (a : I → ℝ) (A : Matrix I I ℝ) (hq : ∀ i, ∃ b d, ∀ t, q i t = b+d*t+c*t^2)
    (i j : I) :
    Integrable (fun t => probe a t (A + diagonal (fun i => q i t)) i j) ∧
    (∫ t, probe a t (A + diagonal (fun i => q i t)) i j) =
      (mask a A + diagonal (fun i => q i (a i)+c)) i j := by
  obtain ⟨b,d,hb⟩ := hq i
  by_cases he : i = j
  · subst j
    simp only [probe,mask,of_apply,Matrix.add_apply,diagonal_apply_eq,hb,
      ← add_assoc,show overlap (a i) (a i) = 1 by simp [overlap],one_mul]
    exact poly_mean (a i) (A i i+b) d c
  simp only [probe,mask,of_apply,Matrix.add_apply,diagonal_apply_ne _ he,add_zero]
  exact product_mean _ _ _

theorem average [DecidableEq I] (a : I → ℝ) (hq : ∀ i, ∃ b d, ∀ t, q i t = b+d*t+c*t^2)
    (hp : ∀ t, (A + diagonal (fun i => q i t)).PosSemidef) :
    (mask a A + diagonal (fun i => q i (a i)+c)).PosSemidef := by
  have h := Mirror.integral (A := fun t => probe a t (A + diagonal (fun i => q i t)))
    MeasurableSet.univ (fun t _ => probe_pos a t (hp t))
    (fun i j => (probe_sum a A hq i j).1.integrableOn)
  convert h using 1
  ext i j
  rw [of_apply,setIntegral_univ]
  exact (probe_sum a A hq i j).2.symm

end Readout

end Kondo
