module

public import Kondo.DemandField

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace OrderingField

open Thermo Readout

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m : ℕ}

theorem quote [Nonempty V] [dv : DecidableEq V]
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (hh : 0 < h) (c : Bool)
    (hi : 0.0004 ≤ gibbs (H o J g u) T false (M η * M η) / (Fintype.card V:ℝ)^2)
    (hs : 3*T*Real.log ((Fintype.card V:ℝ)+1) + 5*T + g ≤ 0.00004*h*(Fintype.card V:ℝ)) :
    0.00012*h ≤ (energyQ (H o J g u) T c - energyQ (H o J g u - h • M η) T c) /
      (Fintype.card V:ℝ) := by
  have he := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  have hr := compare ho hj hp hg hu ht hh.le c
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  dsimp only at hr
  rw [le_div_iff₀ (sq_pos_of_pos hn)] at hi
  rw [le_div_iff₀ hn]
  have hv := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ h*(Fintype.card V:ℝ)⁻¹)
  rw [show h*(Fintype.card V:ℝ)⁻¹*(0.0004*(Fintype.card V:ℝ)^2) =
    0.0004*h*(Fintype.card V:ℝ) by field_simp] at hv
  linarith only [hr,hv,hs]

end OrderingField

end Kondo
