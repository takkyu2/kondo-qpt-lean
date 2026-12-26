module

public import Kondo.BitWire
public import Kondo.BitHam

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold Clifford Mirror

variable {V : Type} [Fintype V] {o p : V → ℕ} {J K : V → V → ℝ} {θ : V → ℝ}

theorem map_wire (ht : ∀ i, θ i * θ i = 1) {X Y : Op V} (he : wire o p ht X = Y) :
    diagonal (diagonalSign o p θ) * X = Y * diagonal (diagonalSign o p θ) := by
  let D := diagonal (diagonalSign o p θ)
  have hh : D * X * D = Y := he
  rw [← hh]
  change D * X = D * X * D * D
  rw [mul_assoc _ D D,show D * D = 1 from diagonalSign_id o p ht,mul_one]

theorem tr_wire (ho : Function.Injective o) (hi : Function.Injective p)
    (ht : ∀ i, θ i * θ i = 1) (hj : ∀ i j, K i j = J i j * (θ i * θ j))
    (g u t : ℝ) (w : V → ℝ) {n : ℕ} (hn : n ≠ 0) :
    trStep o J g u t n w = trStep p K g u t n w := by
  have ha : wire o p ht (-H o J g u) = -H p K g u := by rw [map_neg,wire_H ho hi ht hj]
  have hc (j : Label V) := map_wire ht (wire_leg ho hi ht j)
  simp only [smul_mul_assoc] at hc
  exact relabel (ordering_injective _) (ordering_injective _)
    (by rw [diagonal_transpose,diagonalSign_id o p ht])
    (by rw [diagonal_transpose,diagonalSign_id o p ht])
    (d := fun i : Label V => θ i.1) (fun _ => ht _) (map_wire ht ha) hc _ _ hn

theorem tr_order (ho : Function.Injective o) (hi : Function.Injective p)
    (J : V → V → ℝ) (g u t : ℝ) (w : V → ℝ) {n : ℕ} (hn : n ≠ 0) :
    trStep o J g u t n w = trStep p J g u t n w :=
  tr_wire ho hi (θ := fun _ => 1) (fun _ => one_mul _) (fun _ _ => by simp) g u t w hn

end Pulse

end Kondo
