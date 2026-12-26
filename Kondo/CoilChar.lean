module

public import Kondo.RadialSym
public import Kondo.RadialMid
public import Kondo.BlochIntegral

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Coil

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d : ℝ} {u a : ℂ}


abbrev Grid (N : ℕ) := Torus N
def chi (i j : ZMod N) (k : Grid N) := conj (Bloch.phase k (i,j))
def four (f : Grid N → ℂ) (i j : ZMod N) :=
  (∑ k, chi i j k * f k) / (Fintype.card (Grid N) : ℂ)

@[simp] theorem chi_unit (i j : ZMod N) (k : Grid N) : ‖chi i j k‖=1 := by simp [chi]
@[simp] theorem chi_zero (k : Grid N) : chi 0 0 k = 1 := by simp [chi,Bloch.phase]

theorem chi_add (i j x y : ZMod N) (k : Grid N) :
    chi (i+x) (j+y) k = chi i j k * chi x y k := by
  change conj (Bloch.phase k ((i,j)+(x,y))) = _
  rw [phase_right,map_mul]
  rfl

theorem chi_x (j : ZMod N) (k : Grid N) : chi 1 j k = conj (root k.1) * conj (root (k.2*j)) :=
  by simp [chi,Bloch.phase]

theorem chi_turn (i j : ZMod N) (k : Grid N) :
    chi i j (Radial.turn N k) = chi (-i-j) j k := by
  simp only [chi,Radial.turn,Equiv.coe_fn_mk,Bloch.phase,← root_add]
  congr 2
  ring

theorem F_turn (k : Grid N) : honeyF (Radial.turn N k) = conj (root k.1) * honeyF k := by
  simp only [honeyF,Radial.turn,Equiv.coe_fn_mk,sub_eq_add_neg,root_add,root_neg]
  linear_combination -(Radial.unit _ (root_norm k.1))

theorem rev_turn (k : Grid N) : rev (Radial.turn N k) = rev k := by
  rw [rev,rev,band,band,F_turn,norm_mul,Complex.norm_conj,root_norm,one_mul]

theorem four_swap {f : Grid N → ℂ} (hf : ∀ k : Grid N, f k.swap = f k) (i j : ZMod N) :
    four f i j = four f j i := by
  rw [four,four,← Equiv.sum_comp (Equiv.prodComm _ _) (fun k => chi i j k * f k)]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  change chi i j k.swap * f k.swap = _
  rw [hf]
  simp [chi,Bloch.phase,mul_comm]

end Coil

end Kondo
