module

public import Kondo.BitNorm
public import Kondo.AbsMin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse



variable {V : Type} [Fintype V] {A X : Op V}

theorem rep_power (L : Levels A) (P : Op V) (n : ℕ) :
    L.rep (P^n) = (L.rep P)^n := by
  induction n with
  | zero => simp [L.rep_one]
  | succ n ih => rw [pow_succ,L.rep_mul,ih,pow_succ]

theorem rep_exp (L : Levels A) (t : ℝ) :
    L.rep (slabHeat A t) = diagonal (fun i => Real.exp (-t * L.e i)) := by
  let U : (Op V)ˣ := ⟨L.U,L.Uᵀ,L.right,L.left⟩
  have he : L.rep (slabHeat A t) = exp (L.rep ((-t) • A)) :=
    (Matrix.exp_units_conj' U ((-t) • A)).symm
  rw [he,map_smul,L.rep_self,← Matrix.diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp,← Real.exp_eq_exp_ℝ,Pi.smul_apply,smul_eq_mul]

theorem root_le (hX : Xᵀ = X) (n : ℕ) :
    (minEnergy X ^ 2)^n ≤ trace (X^(2*n)) := by
  obtain ⟨L⟩ := Levels.exists_of_symm hX
  obtain ⟨i,hi⟩ := L.at_bottom
  rw [L.eq_min,L.avg_energy,← hi,← L.trace_rep,rep_power,L.rep_self,
    Matrix.diagonal_pow,Matrix.trace_diagonal]
  simp only [Pi.pow_apply,pow_mul]
  exact single_le_sum (f := fun j => (L.e j ^ 2)^n)
    (fun _ _ => pow_nonneg (sq_nonneg _) _) (mem_univ i)

theorem zero_power (o : V → ℕ) (hA : Aᵀ = A) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 ≤ trace (slabStep o A a 0 ^ n) ∧
    trace (slabStep o A a 0 ^ n) ≤ Fintype.card (Config V) * Real.exp (-a * minEnergy A)^n := by
  obtain ⟨L⟩ := Levels.exists_of_symm hA
  rw [normalized_zero o hA,← slabHeat_eq,← L.trace_rep,rep_power,L.rep_mul,
    rep_exp,Matrix.diagonal_mul_diagonal,Matrix.diagonal_pow,Matrix.trace_diagonal]
  simp only [Pi.pow_apply,← Real.exp_add,show ∀ x : ℝ, -(a/2)*x + -(a/2)*x = -a*x by
    intro x; ring]
  constructor
  · exact sum_nonneg fun i _ => by positivity
  have hb (i : Config V) : Real.exp (-a * L.e i)^n ≤ Real.exp (-a * minEnergy A)^n := by
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    rw [Real.exp_le_exp,L.eq_min,L.avg_energy]
    exact mul_le_mul_of_nonpos_left (L.bottom_le i) (by linarith)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => hb i)

end Pulse

end Kondo
