module

public import Kondo.Choi

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker

namespace Kondo

namespace Choi

variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I]

open scoped Matrix.Norms.Operator
open NormedSpace

variable {F : D → D → Duo I}

theorem Good.exp (h : Good F) : Good (fun a b => exp (F a b)) := by
  apply good_limit (s := (atTop : Filter (Finset ℕ)))
    (G := fun s a b => ∑ n ∈ s, ((n.factorial : ℝ)⁻¹) • (F a b)^n)
  · exact Eventually.of_forall fun s =>
      Good.sum (A := fun n a b => ((n.factorial : ℝ)⁻¹) • (F a b)^n) s
        fun n => (h.pow n).scale (by positivity)
  intro a b
  have he := expSeries_hasSum_exp (𝕂 := ℝ) (F a b)
  simp only [expSeries_apply_eq] at he
  exact he

omit [Fintype D] in
theorem exp_one (x : ℝ) :
    exp (x • (1 : Duo I)) = Real.exp x • (1 : Duo I) := by
  rw [← diagonal_one,← diagonal_smul,Matrix.exp_diagonal,← diagonal_smul]
  congr 1
  ext i
  simp only [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,mul_one,Real.exp_eq_exp_ℝ]

theorem shift {r : ℝ} (h : Good (fun a b => F a b + r • 1)) :
    Good (fun a b => exp (F a b)) := by
  have ht (a b : D) : exp (F a b) = Real.exp (-r) • exp (F a b + r • 1) := by
    have hc : Commute ((-r) • (1 : Duo I)) (F a b + r • 1) :=
      (Commute.one_left _).smul_left _
    have hh := Matrix.exp_add_of_commute _ _ hc
    rwa [show (-r) • (1 : Duo I) + (F a b + r • 1) = F a b by module,exp_one,
      smul_mul_assoc,one_mul] at hh
  simp_rw [ht]
  exact h.exp.scale (Real.exp_pos _).le

end Choi

end Kondo
