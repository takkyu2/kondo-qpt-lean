module

public import Kondo.Fermi

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Levels

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

variable (L : Levels A) [Nonempty I]

def equilibrium (T : ℝ) := L.avg (L.eqm T)

theorem avg_energy : L.equilibrium 0 A = L.bottom := by
  rw [equilibrium,avg_eq,rep_self]
  have he (i : I) : (L.eqm 0).p i * diagonal L.e i i = (L.eqm 0).p i * L.bottom := by
    rcases (L.bottom_le i).eq_or_lt with h|h
    · rw [diagonal_apply_eq,h]
    rw [L.empty_weight h,zero_mul,zero_mul]
  simp only [he,← Finset.sum_mul,Weights.mass,one_mul]

theorem central (T : ℝ) {X : Matrix I I ℝ} (h : X*A = A*X) (Y : Matrix I I ℝ) :
    L.equilibrium T (comm X Y) = 0 := by
  have hh (i j : I) : (L.eqm T).p i * (L.rep X i j * L.rep Y j i) =
      (L.eqm T).p j * (L.rep Y j i * L.rep X i j) := by
    by_cases he : L.e i = L.e j
    · rw [L.eqm_eq he,mul_comm (L.rep X _ _)]
    have he' := L.gap_rep X i j
    rw [comm_eq.mpr h,map_zero,Matrix.zero_apply] at he'
    have hv := (mul_eq_zero.mp he'.symm).resolve_left (sub_ne_zero.mpr (Ne.symm he))
    rw [hv,zero_mul,mul_zero,mul_zero,mul_zero]
  rw [comm,map_sub,sub_eq_zero,equilibrium,avg_eq,avg_eq,rep_mul,rep_mul]
  simp only [Matrix.mul_apply,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hh j i

theorem equal_time (T : ℝ) (X Y : Matrix I I ℝ) :
    ∑ t, L.amp (L.eqm T) X t * L.amp (L.eqm T) Y t * fermi T (L.freq t) =
      L.equilibrium T (Xᵀ * Y) := by
  rw [equilibrium,avg_pair,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [amp_mul,freq]
  linear_combination L.rep X i j * L.rep Y i j * L.grand T i j

def F (T : ℝ) : Matrix (I × I) (I × I) ℂ := diagonal (fun t => (fermi T (L.freq t) : ℂ))

theorem cols_F {D E : Type} (T : ℝ) (X : D → Matrix I I ℝ) (Y : E → Matrix I I ℝ)
    (i : D) (j : E) :
    ((L.cols (L.eqm T) X)ᴴ * L.F T * L.cols (L.eqm T) Y) i j =
      (L.equilibrium T ((X i)ᵀ * Y j) : ℂ) := by
  rw [← equal_time,Complex.ofReal_sum,Matrix.mul_apply]
  apply sum_congr rfl
  intro t _
  simp only [F,Matrix.mul_diagonal,conjTranspose_apply,cols_apply,
    Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

end Levels

namespace Levels

variable {V : Type} [Fintype V] {H₀ : Op V} (L : Levels H₀)

theorem state (T : ℝ) : State (L.equilibrium T) :=
  ⟨L.avg_one _,L.avg_trans _,L.avg_pos _⟩

theorem mean_z (T : ℝ) (h : total V plus * H₀ = H₀ * total V plus) (j : V) :
    L.equilibrium T (atSite j locZ) = 0 := by
  have hh := L.central T h (atSite j raiseSᵀ)
  rw [total_local,z_plus,lift_smul,map_smul,smul_eq_mul] at hh
  linarith

end Levels

end Kondo
