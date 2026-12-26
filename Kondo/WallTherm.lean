module

public import Kondo.HeatGram

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

variable {V : Type} [Fintype V] {o p : V → ℕ} {θ : V → ℝ}
  (ho : Function.Injective o) (hp : Function.Injective p) (ht : ∀ i, θ i * θ i = 1)

open NormedSpace
open scoped Matrix.Norms.Operator

theorem wire_trace (X : Op V) : trace (wire o p ht X) = trace X := by
  let D := diagonal (diagonalSign o p θ)
  change trace (D * X * D) = _
  rw [trace_mul_cycle,show D * D = 1 from diagonalSign_id o p ht,one_mul]

theorem wire_exp (X : Op V) : wire o p ht (exp X) = exp (wire o p ht X) :=
  NormedSpace.map_exp (wire o p ht) (wire o p ht).toLinearMap.continuous_of_finiteDimensional X

include ho hp ht in
theorem field_trace {J K : V → V → ℝ} (hg : ∀ i j, K i j = J i j * (θ i * θ j))
    (g u t : ℝ) (f k : V → ℝ) :
    partitionF o J g u t f k = partitionF p K g u t f k := by
  rw [partition_eq,partition_eq,← wire_trace (p := p) ht,wire_exp,map_smul,field,
    map_add,wire_H ho hp ht hg,wire_source ho hp ht]
  rfl

include ho hp in
theorem order_trace (J : V → V → ℝ) (g u t : ℝ) (f k : V → ℝ) :
    partitionF o J g u t f k = partitionF p J g u t f k :=
  field_trace ho hp (θ := fun _ => 1) (fun _ => one_mul _) (fun _ _ => by simp) g u t f k

end Clifford

end Kondo
