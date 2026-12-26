module

public import Kondo.SliceCap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Pulse Kondo.Flow MeasureTheory

variable {T : Type} [DecidableEq T] {o : T → ℕ} {S R : Finset T} {i : T}
variable {V : Type} [Fintype V] {C D : T → ℝ → Op V} {X : Op V}

theorem end_unique {F G D E : ℝ → Op V} (hf : ∀ x, HasDerivAt F (D x) x)
    (hg : ∀ x, HasDerivAt G (E x) x) (he : ∀ x, D x = E x) (h0 : F 1 = G 1) :
    F = G := by
  have hd (x : ℝ) := (hf x).sub (hg x)
  funext x
  have ht := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => by rw [(hd s).deriv,he,sub_self]) x 1
  simpa [h0,sub_eq_zero] using ht

theorem tail_deriv {F : ℝ → Op V} (hc : Continuous F) (s : ℝ) :
    HasDerivAt (fun t => ∫ x in t..1, F x) (-(F s)) s := by
  let : TopologicalSpace.PseudoMetrizableSpace (Op V) := inferInstanceAs
    (TopologicalSpace.PseudoMetrizableSpace (Config V → Config V → ℝ))
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem board_deriv {W : Type} (S : Finset W) {f g : W → ℝ → Op V}
    (h : ∀ i ∈ S, ∀ x, HasDerivAt (f i) (g i x) x) (s : ℝ) :
    HasDerivAt (fun x => ∑ i ∈ S, f i x) (∑ i ∈ S, g i s) s :=
  HasDerivAt.fun_sum fun i hi => h i hi _

end Polymer

end Kondo
