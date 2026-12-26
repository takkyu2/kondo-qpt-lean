module

public import Kondo.SignBlocks

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace SpinSign

open Choi Fold Sectors

variable {V S I : Type} [Fintype V] [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
  {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u T x : ℝ}

variable {P : Whole S I}

omit [DecidableEq I] [DecidableEq S] [Fintype S] in
theorem closed {α : Type} {f : Filter α} [f.NeBot] {Y : α → Whole S I}
    (h : ∀ᶠ t in f, Preserves (Y t)) (hy : Tendsto Y f (𝓝 P)) : Preserves P := by
  intro s t
  refine good_limit (G := fun x (_ _ : Unit) => blockAt (Y x) s t)
    (h.mono fun _ hx => hx s t) (fun _ _ => ?_)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hy (s,i)) (t,j)

omit [Fintype I] [Fintype S] [DecidableEq S] [DecidableEq I] in
theorem block_sum {D : Type} (Y : D → Whole S I) (f : Finset D) (s t : S) :
    blockAt (∑ d ∈ f, Y d) s t = ∑ d ∈ f, blockAt (Y d) s t := by
  ext i j
  simp only [blockAt,Matrix.of_apply,Matrix.sum_apply]

theorem Preserves.exponential (h : Preserves P) : Preserves (exp P) := by
  apply closed (f := (atTop : Filter (Finset ℕ)))
    (Y := fun f => ∑ n ∈ f, ((n.factorial : ℝ)⁻¹) • P^n)
  · refine Eventually.of_forall fun f s t => ?_
    rw [block_sum]
    exact Choi.Good.sum (A := fun n (_ _ : Unit) =>
      blockAt (((n.factorial : ℝ)⁻¹) • P^n) s t)
      f fun n => (h.pow n s t).scale (by positivity)
  have he := expSeries_hasSum_exp (𝕂 := ℝ) P
  simp only [expSeries_apply_eq] at he
  exact he

theorem Preserves.shift {r : ℝ} (h : Preserves (P+r • 1)) : Preserves (exp P) := by
  have hc : Commute ((-r) • (1 : Whole S I)) (P+r • 1) :=
    (Commute.one_left _).smul_left _
  have hh := Matrix.exp_add_of_commute _ _ hc
  have ht : exp ((-r) • (1 : Whole S I)) = Real.exp (-r) • (1 : Whole S I) := by
    rw [← diagonal_one,← diagonal_smul,Matrix.exp_diagonal,← diagonal_smul]
    congr 1
    ext i
    simp only [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,mul_one,Real.exp_eq_exp_ℝ]
  rw [show (-r) • (1 : Whole S I) + (P+r • 1) = P by module,ht,
    smul_mul_assoc,one_mul] at hh
  rw [hh]
  intro s t
  exact (h.exponential s t).scale (Real.exp_pos _).le

end SpinSign

end Kondo
