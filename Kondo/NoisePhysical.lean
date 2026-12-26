module

public import Kondo.NoiseGrid
public import Kondo.NoiseClose

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V]

/-- A bound for every skew solution of the perturbed Wick equation on
the imaginary-time mesh. The constant is independent of the number of
time slices, sites and the temperature. -/
theorem thermal_occupation_bound (o : V → ℕ) (J : V → V → ℝ) (T : ℝ) (n : ℕ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (ht : 0 < T) (hn : 0 < n) :
    let I := Bool × (Fin n × V) × Bool
    let p := fun x : (Fin n × V) × Bool => ((x.1.1.val:ℝ)*((1/T)/n), x.1.2, x.2)
    let C := Wick.pairing (fun x y => Wick.covariance o J T (p x) (p y))
    ∀ (S : Finset (List I)) (k : I → List I → ℝ) (G : List I → ℝ) (r : ℝ), 0 < r →
      (∀ x, ∑ w ∈ S, |k x w| * (2+r)^w.length ≤ r/2) →
      (∀ A B R, G (A++B++R) = (-1:ℝ)^(A.length*B.length) * G (B++A++R)) →
      (∀ x A, G (x::A) = Wick.cut C x A G + ∑ w ∈ S, k x w * G (w++A)) →
      ∀ w, |G w| ≤ |G []| * (2+r)^w.length := by
  intro I p C S k G r hr hk hs he
  obtain ⟨E⟩ := bare_modes hj
  have hc : C = Gas.kernel (Gas.onGrid E T n) := by
    unfold C
    rw [Wick.covariance_eq E ho hj ht]
    rfl
  rw [hc] at he
  exact Noise.grid_bound E ht hn hr S k G hk hs he

end Kondo
