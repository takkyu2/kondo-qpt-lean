module

public import Kondo.WickActual

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V]

theorem Wick.Gram.close {I D : Type} [Fintype I] [Fintype D] {b r : ℝ}
    {C : I → I → ℝ} {G : List I → ℝ} {K : Wick.Source I}
    (l : Wick.Gram D C b) (h : Wick.Skew G) (he : Wick.Equation C K G)
    (hr : 0 < r) (hk : ∀ x, 2*b + Wick.Frame.fee K (b+r) x ≤ r/2) :
    Wick.Frame.Estimate G r |G []| :=
  l.frame.close h he hr hk

/-- The free thermal Wick recursion in the same occupation space as the
interacting model. At a tie a creator precedes an annihilator. -/
theorem free_thermal_wick (o : V → ℕ) (J : V → V → ℝ) (T : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (ht : 0 < T) :
    let C := Wick.covariance o J T
    let F := fun w : List (Wick.Leg V) => gibbs (kinetic o J) T false ((w.map (Wick.timed o J)).prod)
    (∀ U e, FreeModes J U e → ∀ x y, C x y = if x.2.2 = y.2.2 then
      ∑ k, U x.2.1 k * U y.2.1 k * Real.exp ((y.1-x.1) * e k) *
        (if y.1 < x.1 then fermi T (-e k) else -fermi T (e k)) else 0) ∧
    ∀ x (w : List (Wick.Leg V)), (-1:ℝ)^w.length = -1 → (∀ y ∈ w, Wick.Before x y) →
      F (x::w) = Wick.cut (Wick.pairing C) x w F := by
  intro C F
  constructor
  · intro U e he x y
    let E : Levels (oneBody J) := ⟨U,e,he.1,he.2.1,he.2.2⟩
    exact congrFun (congrFun (Wick.covariance_eq E ho hj ht) x) y
  intro x w hw hb
  obtain ⟨E⟩ := bare_modes hj
  rw [show C = _ from Wick.covariance_eq E ho hj ht]
  exact Wick.free_step E ho hj ht x w hw hb

/-- A weighted bound on solutions of the odd-source equation for the
actual free occupation covariance. This lemma by itself is not a
smallness estimate on the Kondo interaction. -/
theorem occupation_bound (o : V → ℕ) (J : V → V → ℝ) (T : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (ht : 0 < T) :
    let C := Wick.pairing (fun x y : V × Bool => -gibbs (kinetic o J) T false ((c o y.1 y.2)ᵀ * c o x.1 x.2))
    ∀ (S : Finset (List (Bool × V × Bool))) (k : Bool × V × Bool → List (Bool × V × Bool) → ℝ)
      (G : List (Bool × V × Bool) → ℝ) (r : ℝ), 0 < r →
      (∀ x w, w ∈ S → k x w ≠ 0 → (-1:ℝ)^w.length = -1) →
      (∀ x, 2 + ∑ w ∈ S, |k x w| * (1+r)^w.length ≤ r/2) →
      (∀ A B R, G (A++B++R) = (-1:ℝ)^(A.length*B.length) * G (B++A++R)) →
      (∀ x A, G (x::A) = Wick.cut C x A G + ∑ w ∈ S, k x w * G (w++A)) →
      ∀ w, |G w| ≤ |G []| * r^w.length := by
  intro C S k G r hr hk hf hs he
  obtain ⟨E⟩ := bare_modes hj
  let K : Wick.Source (Bool × V × Bool) := ⟨S,k,hk⟩
  have hc : C = Wick.pairing (Wick.slice E T) := by
    exact congrArg Wick.pairing (funext fun x => funext fun y => Wick.occupation E ho hj ht x y)
  rw [hc] at he
  refine (Wick.sliceFactor E T).gram.close (K := K) hs he hr ?_
  intro x
  rw [mul_one]
  exact hf x

end Kondo
