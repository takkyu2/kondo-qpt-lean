module

public import Kondo.QuartResponse
public import Kondo.BridgeScreen

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype X] [Fintype V] {π : X → V} {J : X → Dir → ℝ}
  {F L : X → X → ℝ} {g dt β u σ τ : ℝ}
variable {N D : Type} [Fintype N] [Fintype D] {s : Spins π} {f₀ f : Obs X} {S : Finset V}
  {w : List X} {φ : X → ℝ} {η : ℝ}

def scalar (w : List X) (J : X → Dir → ℝ) (φ : X → ℝ) (F L : X → X → ℝ) (u : ℝ) (f : Obs X) :=
  series w J φ F L u f []

def mean (w : List X) (J : X → Dir → ℝ) (φ : X → ℝ) (F L : X → X → ℝ) (u : ℝ)
    (f₀ f : Obs X) := scalar w J φ F L u f / scalar w J φ F L u f₀

theorem Screen.difference (d : Screen g u σ τ) (hd : 0 < dt) (hβ : 0 < β) (ht : τ*β ≤ 1)
    (p : Propagators π F L 8192 σ dt β) (htie : ∀ x, F x x = -(1/2))
    (hj : ∀ x a, |J x a| ≤ dt*g/4)
    (hη : 0 < η) (hηg : η ≤ g^3) (he : ∀ x, |φ x| ≤ dt*η)
    (hf₀ : Good s ∅ f₀) (hb : f₀ (blank X Mark) = 1)
    (A : Wick.Factor N (diagonalSpin L) (8192*σ))
    {q₀ : Field X → ℕ} (tri : Noise.Tri D (kernel F) q₀ 1) (hw : Surface w)
    (ha : scalar w J φ F L (dt*u) f₀ ≠ 0) (hz : scalar w J 0 F L (dt*u) f₀ ≠ 0)
    (hf : Good s S f) :
    |mean w J φ F L (dt*u) f₀ f - mean w J 0 F L (dt*u) f₀ f| ≤ vol S * η / g^3 := by
  let a := (scalar w J φ F L (dt*u) f₀)⁻¹
  let b := (scalar w J 0 F L (dt*u) f₀)⁻¹
  let z := compareFields hw J φ F L (dt*u) a b (g^3 / η)
  have hg := d.pos
  have hφ (q : Bool) (x : X) : |z.field q x| ≤ dt*g^3 := by
    cases q
    · change |(g^3 / η) * φ x| ≤ _
      rw [abs_mul,abs_of_pos (by positivity : 0 < g^3 / η)]
      exact (mul_le_mul_of_nonneg_left (he x) (by positivity)).trans_eq (by field_simp)
    exact (he x).trans (mul_le_mul_of_nonneg_left hηg hd.le)
  have hu (f : Obs X) : z.val false f [] =
      g^3 / η * (mean w J φ F L (dt*u) f₀ f - mean w J 0 F L (dt*u) f₀ f) := by
    change g^3/η * (a*scalar w J φ F L (dt*u) f - b*scalar w J 0 F L (dt*u) f) = _
    simp only [mean,a,b,div_eq_inv_mul]
  have hv (q : Bool) : |z.val q f₀ []| ≤ 1 := by
    cases q
    · simp [hu,mean,ha,hz]
    change |a * scalar w J φ F L (dt*u) f₀| ≤ 1
    simp [a,ha]
  have hz' : Law (dt*u) z := law_fields _ _ _ _ _ _ _ _ _
  obtain ⟨c,hc⟩ := d.criterion hd hβ ht p htie A hj hφ hz' (d.high tri A)
  have hh := hc.spin hf₀ hb hv A.gram false hf
  rw [hu,abs_mul,abs_of_pos (by positivity : 0 < g^3/η)] at hh
  rw [le_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div,div_le_iff₀ hη] at hh
  rwa [mul_comm _ (g^3)]

end Gas.Hub

end Kondo
