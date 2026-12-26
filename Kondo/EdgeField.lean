module

public import Kondo.EdgeSize
public import Kondo.CubeSlab

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Mirror

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

variable {L : V → V → ℝ} {η : V → ℝ}

theorem field_scale (o : V → ℕ) (hA : Aᵀ = A) (ha : 0 < a)
    (he : ∀ (n : ℕ), n ≠ 0 → ∀ f : V → ℝ,
      trace ((slabStep o A a (twist L η f))^n)^2 ≤
        Real.exp ((n:ℝ)/a^2 * edges L f / 2) * trace ((slabStep o A a 0)^n)^2)
    (f : V → ℝ) (s : ℝ) (ρ : Op V →ₗ[ℝ] ℝ) (hρ : State ρ) :
    |ρ (slabStep o A a (s • twist L η f))| ≤
      Real.exp (edges L f/(4*a^2)*s^2 - a*minEnergy A) := by
  have hh := slab_ground o hA ha _ (d := edges L (s • f)) (fun n hn => he n hn (s • f)) hρ
  rw [twist_scale,edges_scale,mul_div_assoc,mul_comm (s^2)] at hh
  exact hh

theorem ir_price (ha : 0 < a) {e d x : ℝ} (h : d ≤ 6*e) (hx : 0 ≤ x) :
    (e/(4*a^2)+4*d) * (a*x) ≤ (1/(2*a) + 48*a) * (e/2) * x := by
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hx
  calc
    _ ≤ (e/(4*a^2)+4*(6*e))*a := by gcongr
    _ = _ := by field_simp;ring

end Pulse

end Kondo
