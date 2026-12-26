module

public import Kondo.Outcomes
public import Kondo.Dictionary
public import Kondo.SpinWard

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

omit [Fintype I] [Fintype T] in
theorem diag_sum [DecidableEq I] (s : Finset T) (f : T → I → ℝ) :
    (∑ t ∈ s, diagonal (f t)) = diagonal (fun i => ∑ t ∈ s, f t i) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.sum_apply,h]

def spinVal (i : V) (x : Config V) := Fold.zval (Fold.spin (x i))

theorem diag_z (i : V) : atSite i locZ = diagonal (spinVal i) := by
  apply op_ext
  intro v
  funext x
  rw [act,diagonal_action,spinVal]
  have he := Fold.bits_z (Fold.spin (x i)) (Fold.up (x i)) (Fold.hole (x i))
    (fun w => v (Function.update x i w))
  simpa only [Fold.basis_recover,Function.update_eq_self] using he

def value (f : V → ℝ) (x : Config V) := ∑ i, f i * spinVal i x

theorem diag_M (f : V → ℝ) : M f = diagonal (value f) := by
  simp only [M,diag_z,← diagonal_smul]
  exact diag_sum univ (fun i => f i • spinVal i)

def read (F : T → V → ℝ) (η : V → ℝ) (k : T) :=
  value (fun i => F k i*η i)

def drive (G : T → V → ℝ) (y : T → ℝ) (i : V) := ∑ k, G k i*y k

def adjusted (K : V → V → ℝ) (η : V → ℝ) (x : Config V) (f : V → ℝ) :=
  ∑ i, ∑ j, (K i j * (f j-f i)) * (η i*spinVal i x - f i/2)

theorem bent_form (K : V → V → ℝ) (η f : V → ℝ) :
    bentSpin K η f = rkky K η + diagonal (fun x => adjusted K η x f) := by
  have he (c : ℝ) : c • (1 : Op V) = diagonal (fun _ => c) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  simp only [bentSpin,Nat.cast_ofNat,diag_z,he,← diagonal_smul,diagonal_sub,
    diag_sum,Pi.smul_apply,smul_eq_mul,adjusted]

end Readout

end Kondo
