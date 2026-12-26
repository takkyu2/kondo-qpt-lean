module

public import Kondo.WireMap
public import Kondo.Eom

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

variable {V : Type} [Fintype V] {o p : V → ℕ} {θ : V → ℝ}
  (ho : Function.Injective o) (hp : Function.Injective p) (ht : ∀ i, θ i * θ i = 1)

theorem el_even : EvenLocal elZ := by
  have h (s : Bool) : EvenLocal ((lower s)ᵀ * lower s) := by
    have hh : Graded false ((lower s)ᵀ * lower s) := (lower_odd s).transpose.mul (lower_odd s)
    simpa only [Graded,EvenLocal,sign_false,one_smul] using hh
  unfold EvenLocal at *
  simp only [elZ,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,h]

include ho hp in
theorem wire_H {J K : V → V → ℝ} (hg : ∀ i j, K i j = J i j * (θ i * θ j)) (g u : ℝ) :
    wire o p ht (H o J g u) = H p K g u := by
  change wire o p ht (kinetic o J + ∑ i, atSite i (vertex g u)) =
    kinetic p K + ∑ i, atSite i (vertex g u)
  simp only [kinetic,map_add,map_neg,map_sum,map_smul,map_mul,wire_t,wire_c ho hp ht,
    transpose_smul,smul_mul_assoc,mul_smul_comm,smul_smul,wire_even ho hp ht _ (vertex_even g u),
    hg,mul_comm (θ _) (θ _)]

include ho hp in
theorem wire_source (f k : V → ℝ) : wire o p ht (source f k) = source f k := by
  simp only [source,M,map_add,map_sum,map_smul,wire_even ho hp ht _ z_even,
    wire_even ho hp ht _ el_even]

include ho hp ht in
theorem field_min {J K : V → V → ℝ} (hg : ∀ i j, K i j = J i j * (θ i * θ j))
    (g u : ℝ) (f k : V → ℝ) :
    minEnergy (field o J g u f k) = minEnergy (field p K g u f k) := by
  rw [← wire_min (p := p) ht,field,map_add,wire_H ho hp ht hg,wire_source ho hp ht]
  rfl

include ho hp in
theorem order_min (J : V → V → ℝ) (g u : ℝ) (f k : V → ℝ) :
    minEnergy (field o J g u f k) = minEnergy (field p J g u f k) :=
  field_min ho hp (θ := fun _ => 1) (fun _ => one_mul _) (fun _ _ => by simp) g u f k

end Clifford

end Kondo
