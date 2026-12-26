module

public import Kondo.GasMass

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {T : Type} [DecidableEq T] {N : T → Finset T} {w q : T → ℝ}
  {R S U : Finset T} {i : T} {b : ℝ}

/-- In the absence of an isolated term one obtains a further factor, linear
in the total activity in the specified neighbourhood. -/
def rate (q : T → ℝ) (R U : Finset T) (zero : Bool) :=
  if zero then mass q R U else 1

theorem absorb (d : Dilute N w q) (hi : i ∈ R) (hu : i ∈ U)
    (hb : 0 ≤ b) (z : Bool) {x y : ℝ} (hx : 0 ≤ x) (hy : (1 - q i) * x ≤ y) :
    cost q b R (U.erase i) * rate q R (U.erase i) z * x +
      cost q b R (U.erase i) * q i * x ≤ cost q b R U * rate q R U z * y := by
  let D := cost q b R (U.erase i)
  have hd : 0 ≤ D := mul_nonneg hb (Real.exp_pos _).le
  have hq := d.q0 i
  have he := pay d i
  have hr : 0 ≤ rate q R U z := by
    unfold rate
    split
    · exact mass_pos d
    · norm_num
  have step : rate q R (U.erase i) z + q i ≤
      rate q R U z * (Real.exp (3 * q i) * (1 - q i)) := by
    cases z
    · simpa [rate] using he
    · simp only [rate,↓reduceIte,← mass_erase hi hu]
      exact le_mul_of_one_le_right (mass_pos d) ((le_add_of_nonneg_right hq).trans he)
  rw [cost_erase hi hu]
  calc
    _ = D * (rate q R (U.erase i) z + q i) * x := by unfold D; ring
    _ ≤ D * (rate q R U z * (Real.exp (3 * q i) * (1 - q i))) * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left step hd) hx
    _ = D * Real.exp (3 * q i) * rate q R U z * ((1 - q i) * x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy (by change 0 ≤ D * _ * _; positivity)

end Polymer

end Kondo
