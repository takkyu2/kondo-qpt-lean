module

public import Kondo.WallTherm
public import Kondo.ThermoFree

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

open Thermo

variable {V W D : Type} [Fintype V] [Fintype W] [Fintype D] {e : D × V ≃ W}
  {o p : V → ℕ} {J : V → V → ℝ} {η : V → ℝ} {A B : Op V}
  {g u h T : ℝ} {m n l : ℕ}

open Clifford

theorem rewire (ho : Function.Injective o) (hp : Function.Injective p)
    (J : V → V → ℝ) (η : V → ℝ) (g u T h : ℝ) :
    free (H o J g u - h • M η) T = free (H p J g u - h • M η) T := by
  have ht : ∀ i : V, (fun _ => (1:ℝ)) i * (fun _ => (1:ℝ)) i = 1 := fun _ => one_mul _
  have hg : ∀ i j, J i j = J i j * ((fun _ : V => (1:ℝ)) i * (fun _ : V => (1:ℝ)) j) := by simp
  rw [free,free,heat,heat,← wire_trace (p:=p) ht,wire_exp,map_smul,map_sub,map_smul,
    wire_H ho hp ht hg]
  simp only [M,map_sum,map_smul,wire_even ho hp ht _ z_even]

end Tiling

end Kondo
