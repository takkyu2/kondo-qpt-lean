module

public import Kondo.SquareState

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluctuation

open Kondo.Flow

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {A B : Op V} {g u T h s δ : ℝ} {m : ℕ}

theorem exp_side {x : ℝ} (r : ℝ) (hx : 0 ≤ x) :
    x^2 ≤ 2*r^2+2*Real.exp (2*x-2*r) := by
  have hh := Real.exp_pos (2*x-2*r)
  by_cases h : x ≤ r
  · nlinarith only [hh,sq_nonneg r,pow_le_pow_left₀ hx h 2]
  have he : x-r ≤ Real.exp (x-r) := by linarith only [Real.add_one_le_exp (x-r)]
  have hs := pow_le_pow_left₀ (by linarith only [h]) he 2
  rw [sq (Real.exp _),← Real.exp_add,show x-r+(x-r) = 2*x-2*r by ring] at hs
  nlinarith only [hs,sq_nonneg (x-2*r)]

theorem exp_both (s x : ℝ) {r : ℝ} :
    s^2*(x*x) ≤ 2*r^2+2*Real.exp (2*s*x-2*r)+2*Real.exp (2*s*(-x)-2*r) := by
  rcases le_total 0 (s*x) with hx|hx
  · have he := exp_side r hx
    rw [← mul_assoc] at he
    linarith only [he,Real.exp_pos (2*s*(-x)-2*r)]
  have he := exp_side r (neg_nonneg.mpr hx)
  rw [← mul_neg,← mul_assoc] at he
  linarith only [he,Real.exp_pos (2*s*x-2*r)]

theorem square_mgf [dv : DecidableEq V] (hw : State ω) {r : ℝ} (hr : 1 ≤ r)
    (hp : ω (diagonal fun i => Real.exp (2*s*value η i-2*r)) ≤ 1)
    (hn : ω (diagonal fun i => Real.exp (2*s*value (-η) i-2*r)) ≤ 1) :
    s^2 * ω (M η*M η) ≤ 6*r^2 := by
  have hd := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  have he : s^2 * ω (M η*M η) ≤ 2*r^2 +
      2*ω (diagonal fun i => Real.exp (2*s*value η i-2*r)) +
      2*ω (diagonal fun i => Real.exp (2*s*value (-η) i-2*r)) := by
    rw [← diag_const hw (2*r^2),diag_M,diagonal_mul_diagonal]
    simp only [← smul_eq_mul (s^2),← smul_eq_mul (2:ℝ) (ω _),← map_smul,← map_add,
      ← diagonal_smul,diagonal_add]
    apply diag_le hw
    intro i
    have hm : value (-η) i = -value η i := by simp [value,neg_mul]
    simp only [Pi.smul_apply,smul_eq_mul,hm]
    exact exp_both s (value η i)
  nlinarith only [hp,hn,he,hr]

end Fluctuation

end Kondo
