module

public import Kondo.TileBonds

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

theorem face (a : Axis) (t : Period m) :
    (∑ x : Cube m, if x a=t then (1:ℝ) else 0) = ((4*m+6:ℕ):ℝ)^2 := by
  let f (b : Axis) (y : Period m) := if b=a then (if y=t then (1:ℝ) else 0) else 1
  have hh (x : Cube m) : (if x a=t then (1:ℝ) else 0) = ∏ b, f b (x b) := by
    rw [prod_eq_single a] <;> simp [f]; intros; simp_all
  simp only [hh]
  rw [← Fintype.prod_sum (κ:=fun _ => Period m) f,Fin.prod_univ_three]
  fin_cases a <;> simp [f,Period,ZMod.card,sq]

end Tiling

end Kondo
