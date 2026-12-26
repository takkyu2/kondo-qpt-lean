module

public import Kondo.HalfC

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V] {A B : Op V} {η : V → ℝ} {T : ℝ}

def heat (A : Op V) (T : ℝ) := NormedSpace.exp ((-1/T) • A)

/-- Imaginary-time evolution uses the same real exponential as the Gibbs weight. -/
def Slab.motion (A X : Op V) (x : ℝ) : Op V :=
  NormedSpace.exp (x • A) * X * NormedSpace.exp ((-x) • A)

def partitionQ (A : Op V) (T : ℝ) (canonical : Bool) :=
  Matrix.trace (heat A T * selectQ V canonical)

def gibbs (A : Op V) (T : ℝ) (canonical : Bool) : Op V →ₗ[ℝ] ℝ where
  toFun X := Matrix.trace (heat A T * (selectQ V canonical * X * selectQ V canonical)) /
    partitionQ A T canonical
  map_add' X Y := by simp only [mul_add,add_mul,Matrix.trace_add,add_div]
  map_smul' t X := by simp only [mul_smul_comm,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,
    RingHom.id_apply,mul_div_assoc]

namespace Levels

variable (L : Levels A)

theorem trace_rep (X : Op V) : (L.rep X).trace = X.trace := by
  rw [rep_eq,Matrix.trace_mul_cycle,L.right,one_mul]

theorem heat_rep (T : ℝ) :
    L.rep (heat A T) = diagonal (fun i => Real.exp (-L.e i/T)) := by
  let U : (Op V)ˣ := ⟨L.U,L.Uᵀ,L.right,L.left⟩
  have he : L.rep (heat A T) = NormedSpace.exp (L.rep ((-1/T) • A)) :=
    (Matrix.exp_units_conj' U ((-1/T) • A)).symm
  rw [he,map_smul,rep_self,← Matrix.diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp,← Real.exp_eq_exp_ℝ,Pi.smul_apply,smul_eq_mul]
  congr 1
  ring

theorem heat_trace (T : ℝ) (X : Op V) :
    (heat A T * X).trace = ∑ i, Real.exp (-L.e i/T) * L.rep X i i := by
  rw [← L.trace_rep,rep_mul,heat_rep]
  simp [Matrix.trace]

theorem gibbs_eq (T : ℝ) (c : Bool) (X : Op V) :
    gibbs A T c X =
      (∑ i, Real.exp (-L.e i/T) * L.rep (selectQ V c * X * selectQ V c) i i) /
        partitionQ A T c := by
  change Matrix.trace (heat A T * (selectQ V c * X * selectQ V c)) / partitionQ A T c = _
  rw [L.heat_trace]

end Levels

end Kondo
