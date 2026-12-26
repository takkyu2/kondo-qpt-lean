module

public import Kondo.RouteEquation
public import Kondo.RouteLoc
public import Kondo.CWalkPole

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

def amp (s : ℝ) (t : Z) (u : ℂ →ₗ[ℝ] ℝ) (m : ℕ) (z : Z) :=
    parity z * u (freeR (cubeJ m) s (loc m t z) 0)

theorem amp_step (t z : Z) (hs : 0 < s) (m : ℕ) (u : ℂ →ₗ[ℝ] ℝ) (q : ℝ) :
    let x := loc m t z
    (s^2+(6+q)) * amp s t u m z =
      parity z * u (cubeJ m x 0 - Complex.I * s * (if x = 0 then 1 else 0)) +
        stepOp q (amp s t u m) z := by
  have hu (c : ℝ) (w : ℂ) : u ((c : ℂ)*w) = c * u w := u.map_smul c w
  have he := equation (loc m t z) hs
  dsimp only at he ⊢
  rw [← he,map_add,hu,map_sum,stepOp]
  have ht : (∑ a, (amp s t u m (z+E a)+amp s t u m (z-E a))) =
      -parity z * ∑ a, u (freeR (cubeJ m) s (loc m t z+delta (a,true)+delta (a,true)) 0 +
        freeR (cubeJ m) s (loc m t z-delta (a,true)-delta (a,true)) 0) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [amp,amp,(parity_step _ _).1,(parity_step _ _).2,(loc_step ..).1,(loc_step ..).2,
      map_add,mul_add]
  rw [ht,amp]
  ring

theorem amp_le (t z : Z) (_hs : 0 < s) (m : ℕ) {u : ℂ →ₗ[ℝ] ℝ}
    (hu : ∀ w, |u w| ≤ ‖w‖) : amp s t u m z ^ 2 ≤ CWalk.pole (loc m t z) s := by
  rw [amp,mul_pow,parity_sq,one_mul,CWalk.pole,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hu _) _

end Routes

end Kondo
