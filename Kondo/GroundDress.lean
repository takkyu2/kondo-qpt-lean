module

public import Kondo.GroundEntries
public import Kondo.QuadDress

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse



variable {V : Type} [Fintype V] {A X Y B N D : Op V} {e a d c : ℝ}
    {i : Config V} {ω : Op V →ₗ[ℝ] ℝ}

theorem unweighted {o : V → ℕ} (L : Levels A) (hA : Aᵀ = A)
    (i : Config V) (f : V → ℝ) (e : ℝ) (s : ℝ)
    (he : ∀ ω, State ω → |ω (slabStep o A a (s • f))| ≤ Real.exp (c*s^2-a*e)) (M : Op V) :
    column L i (Mᵀ * slabCenter o A a (s • f) * M) ≤
      Real.exp (c*s^2) * column L i (Mᵀ * anchor A a e * M) := by
  let R := slabHeat A (-(a/2))
  have hh := col_bound L i he (R*M)
  rw [slab_center,anchor_sq hA]
  rw [transpose_mul,sub_eq_add_neg,← neg_mul,Real.exp_add] at hh
  simp only [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,mul_assoc,R] at hh ⊢
  exact hh

end Pulse

end Kondo
