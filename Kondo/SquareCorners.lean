module

public import Kondo.DemandDiag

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

theorem mix_bound (hw : State ω) {a b : V → ℝ} {p B : ℝ} (hp : 0 ≤ p)
    (hq : p ≤ 1) (he : ∀ i, η i = p*a i+(1-p)*b i)
    (ha : ω (M a*M a) ≤ B) (hb : ω (M b*M b) ≤ B) :
    ω (M η*M η) ≤ B := by
  have hv (x : Config V) : value η x = p*value a x + (1-p)*value b x := by
    simp only [value,Finset.mul_sum,← sum_add_distrib,he]
    apply sum_congr rfl
    intro i _
    ring
  have h : ω (M η*M η) ≤ p*ω (M a*M a)+(1-p)*ω (M b*M b) := by
    simp only [diag_M,diagonal_mul_diagonal]
    rw [← smul_eq_mul,← smul_eq_mul (1-p),← map_smul,← map_smul,← map_add,
      ← diagonal_smul,← diagonal_smul,diagonal_add]
    apply diag_le hw
    intro x
    simp only [Pi.smul_apply,smul_eq_mul,hv]
    linarith only [mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hq))
      (sq_nonneg (value a x-value b x))]
  linarith only [h,mul_le_mul_of_nonneg_left ha hp,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hq)]

theorem corners [dv : DecidableEq V] (hw : State ω) {b : ℝ}
    (hl : ∀ f : V → ℝ, (∀ i, f i*f i = 1) → ω (M f*M f) ≤ b) :
    ∀ f : V → ℝ, (∀ i, |f i| ≤ 1) → ω (M f*M f) ≤ b := by
  have hd := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  suffices h : ∀ S : Finset V, ∀ f : V → ℝ, (∀ i, |f i| ≤ 1) →
      (∀ i, i ∉ S → f i*f i = 1) → ω (M f*M f) ≤ b from
    fun f hf => h univ f hf (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun f _ hh => hl f (fun i => hh i (notMem_empty i))
  | @insert i S hi ih =>
    intro f hf hs
    let a (v : ℝ) := fun j => if j = i then v else f j
    have hv (v : ℝ) (h : v*v = 1) : ω (M (a v)*M (a v)) ≤ b := by
      apply ih
      · intro j
        by_cases hj : j=i
        · simp only [a,ite_eq_left hj]
          rw [abs_le]
          constructor <;> nlinarith only [h]
        simpa [a,hj] using hf j
      intro j hj
      by_cases he : j=i
      · simp [a,he,h]
      simpa [a,he] using hs j (by simp [he,hj])
    have h := abs_le.mp (hf i)
    apply mix_bound hw (p := (1+f i)/2) (by linarith) (by linarith) _
      (hv 1 (by norm_num)) (hv (-1) (by norm_num))
    intro j
    by_cases hj : j=i <;> simp [a,hj] <;> ring

end Fluctuation

end Kondo
