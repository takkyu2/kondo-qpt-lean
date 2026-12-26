module

public import Kondo.BlochChar
public import Kondo.JointBasis

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bloch

open Real DOS Diffusion
open scoped ComplexConjugate

variable {N L : ℕ} [NeZero N] {x y a b z u v : ℂ} {s d g r t : ℝ}

variable {E : Matrix (Honey L) (Honey L) ℝ} {v : Honey L → ℝ}

def plane (k : Point L) (a : Bool → ℂ) (i : Honey L) := a i.1 * phase k i.2

def lift (v : Honey L → ℝ) (k : Point L) (b : Bool) : ℂ :=
  ∑ x, conj (phase k x)*(v (b,x):ℂ)

theorem proj (v : Honey L → ℝ) (k : Point L) (i : Honey L) :
    plane k (lift v k) i = ∑ x, conj (phase k x)*(v (shiftBy x i):ℂ) := by
  rw [plane,lift,← Equiv.sum_comp (Equiv.addLeft i.2)
    (fun x => conj (phase k x)*(v (i.1,x):ℂ)),Finset.sum_mul]
  apply sum_congr rfl
  intro x _
  have hh : phase k i.2 * conj (phase k i.2) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_unit]
    norm_num
  simp only [Equiv.coe_addLeft,phase_right,map_mul,shiftBy]
  linear_combination (conj (phase k x)*(v (i.1,i.2+x):ℂ)) * hh

theorem lift_eigen (ht : Diffusion.Invariant E) (he : E *ᵥ v = r • v) (k : Point L) (i : Honey L) :
    (∑ j, (E i j:ℂ)*plane k (lift v k) j) = (r:ℂ)*plane k (lift v k) i := by
  simp only [proj,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  let p : Equiv.Perm (Honey L) := Equiv.prodCongr (Equiv.refl Bool) (Equiv.addRight x)
  have hh : (∑ j, (E i j:ℂ)*(v (shiftBy x j):ℂ)) = (r:ℂ)*v (shiftBy x i) := by
    have hy := congrFun he (shiftBy x i)
    rw [mulVec,dotProduct,← Equiv.sum_comp p] at hy
    change ∑ j, E (shiftBy x i) (shiftBy x j)*v (shiftBy x j) = r*v (shiftBy x i) at hy
    have ht' : ∀ i j, E (shiftBy x i) (shiftBy x j) = E i j := ht x
    simp only [ht'] at hy
    exact_mod_cast hy
  simp only [mul_left_comm (E i _ : ℂ) (conj _),← Finset.mul_sum,hh]
  ring

end Bloch

end Kondo
