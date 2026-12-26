module

public import Kondo.ReturnBin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Trinomial

open Real

variable {n k : ℕ} {x y z : ℝ}

open DOS
open scoped ComplexConjugate

variable {L N : ℕ} [NeZero N]

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] {J : V → V → ℝ} {v : V}
    {r : D → ℝ} {w : D → V → ℂ}

theorem step (h : Modes J v r w) (n : ℕ) (k : D) :
    (hopping J)^(2*n) *ᵥ w k = ((r k:ℂ)^(2*n)) • w k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,pow_add,pow_add,pow_two (hopping J),← mulVec_mulVec,← mulVec_mulVec,
      h.eigen,mulVec_smul,ih,smul_smul,mul_comm]

theorem mode_sum (h : Modes J v r w) (n : ℕ) :
    (Matrix.of J ^ (2*n)) v v * Fintype.card D = ∑ k, (r k)^(2*n) := by
  let B := (hopping J)^(2*n)
  have ha : (∑ k, (B *ᵥ w k) v) = ∑ k, ((r k:ℂ)^(2*n)) := by
    simp only [B,step h,Pi.smul_apply,smul_eq_mul,h.unit,mul_one]
  have hb : (∑ k, (B *ᵥ w k) v) = B v v * Fintype.card D := by
    simp only [mulVec,dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,h.sum]
    simp [mul_ite]
  have hm : ((Matrix.of J ^ (2*n)).map Complex.ofRealHom) = B := by
    rw [Matrix.map_pow]
    rfl
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  simp only [Complex.ofReal_pow]
  rw [← ha,hb,← hm]
  rfl

end Trinomial

end Kondo
