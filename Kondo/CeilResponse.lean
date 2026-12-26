module

public import Kondo.CeilControl

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {X V : Type} [Fintype X] [Fintype V] {π : X → V} {F L : X → X → ℝ}
  {g B σ dt β : ℝ} {J : X → Dir → ℝ} {u : Response J F L}

variable {N : Type} [Fintype N] {s : Spins π} {f₀ f : Obs X} {S : Finset V}
  {w : List X} {φ : X → ℝ} {η : ℝ}

/-- Unnormalized finite sum. The auxiliary covariance drops out at
the empty external word. -/
def scalar (w : List X) (J : X → Dir → ℝ) (φ : X → ℝ) (F L : X → X → ℝ) (f : Obs X) :=
  sumState w J φ F L f []

def mean (w : List X) (J : X → Dir → ℝ) (φ : X → ℝ) (F L : X → X → ℝ)
    (f₀ f : Obs X) := scalar w J φ F L f / scalar w J φ F L f₀

theorem Range.difference (k : Range g B dt β) (p : Propagators π F L B (band B g) dt β)
    (hj : ∀ x a, |J x a| ≤ dt*g)
    (hη : 0 < η) (hηg : η ≤ g^3) (he : ∀ x, |φ x| ≤ dt*η)
    (hf₀ : Good s ∅ f₀) (hb : f₀ (blank X Mark) = 1)
    (A : Wick.Factor N (diagonalSpin L) (width B g)) (hw : Surface w)
    (ha : scalar w J φ F L f₀ ≠ 0) (hz : scalar w J 0 F L f₀ ≠ 0)
    (hf : Good s S f) :
    |mean w J φ F L f₀ f - mean w J 0 F L f₀ f| ≤ vol S * η / g^3 := by
  let a := (scalar w J φ F L f₀)⁻¹
  let b := (scalar w J 0 F L f₀)⁻¹
  let u := response hw J φ F L a b (g^3 / η)
  have hg := k.g0
  have ht (q : Bool) (x : X) : |u.field q x| ≤ dt*g^3 := by
    cases q
    · change |(g^3 / η) * φ x| ≤ _
      rw [abs_mul,abs_of_pos (by positivity : 0 < g^3 / η)]
      exact (mul_le_mul_of_nonneg_left (he x) (by positivity)).trans_eq (by field_simp)
    exact (he x).trans (mul_le_mul_of_nonneg_left hηg k.step.le)
  have hu (f : Obs X) : u.val false f [] =
      g^3 / η * (mean w J φ F L f₀ f - mean w J 0 F L f₀ f) := by
    change g^3/η * (a*scalar w J φ F L f - b*scalar w J 0 F L f) = _
    simp only [mean,a,b,div_eq_inv_mul]
  have hv (q : Bool) : |u.val q f₀ []| ≤ 1 := by
    cases q
    · simp [hu,mean,ha,hz]
    change |a * scalar w J φ F L f₀| ≤ 1
    simp [a,ha]
  have hh := k.control p hj ht hf₀ hb hv A false hf
  rw [hu,abs_mul,abs_of_pos (by positivity : 0 < g^3/η)] at hh
  rw [le_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div,div_le_iff₀ hη] at hh
  rwa [mul_comm _ (g^3)]

end Gas

end Kondo
