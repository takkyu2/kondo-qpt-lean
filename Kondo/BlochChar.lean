module

public import Kondo.WalkShift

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

abbrev Torus (N : ℕ) := ZMod N × ZMod N

def phase (k x : Torus N) := root (k.1*x.1) * root (k.2*x.2)

theorem phase_right (k p q : Torus N) : phase k (p+q) = phase k p * phase k q := by
  simp only [phase,Prod.fst_add,Prod.snd_add,mul_add,root_add]
  ring

theorem phase_swap (k p : Torus N) : phase k p = phase p k := by
  rw [phase,phase,mul_comm k.1,mul_comm k.2]

theorem phase_left (p q k : Torus N) : phase (p+q) k = phase p k * phase q k := by
  rw [phase_swap,phase_right,phase_swap k p,phase_swap k q]

@[simp] theorem phase_zero (k : Torus N) : phase k 0 = 1 := by
  simp [phase]

@[simp] theorem phase_neg (k p : Torus N) : phase k (-p) = conj (phase k p) := by
  simp [phase]

@[simp] theorem phase_unit (k p : Torus N) : ‖phase k p‖ = 1 := by
  simp [phase]

theorem phase_sum (x : Torus N) :
    ∑ k, phase k x = if x = 0 then (Fintype.card (Torus N):ℂ) else 0 := by
  simp only [phase,Torus,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,char_sum,
    Fintype.card_prod,ZMod.card,Nat.cast_mul,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  split_ifs <;> simp_all

theorem phase_pair (x y : Torus N) :
    (∑ k, phase k x * conj (phase k y)) =
      if x=y then (Fintype.card (Torus N):ℂ) else 0 := by
  simp only [← phase_neg,← phase_right,← sub_eq_add_neg,phase_sum,sub_eq_zero]

end Bloch

end Kondo
