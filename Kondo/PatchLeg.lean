module

public import Kondo.PatchTest

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {T b d m : ℝ}

namespace Levels

variable (L : Levels A) (E : Levels (oneBody J))

theorem patch_half (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (he : Eom A o J g u) (hg : 0 ≤ g) (ht : 0 ≤ T) (hb : 0 ≤ b) (hbt : 2*b*T ≤ 1)
    (d : ℝ) (j : V) (t : Bool) (hw : Bound (L.cols (L.eqm T) (sources o g u (!t))) m) :
    patchNorm (L.equilibrium T) o g j t ≤ (g/2) * Real.sqrt 2 * legLoss E b d m j := by
  let p := spinPatch (L.equilibrium T) o g j t
  have h := L.one_sided E ho hj he ht hb hbt d j (!t) hw (patchTest o j t p)
    (fun i => by rw [patch_cross ho,map_zero])
  have hn := legLoss_nn E hb hw.1 d j
  have hs := L.test_size (L.eqm T) ho j t p
  have hh : size p ^ 2 ≤ size p * ((g/2) * Real.sqrt 2 * legLoss E b d m j) := by
    calc
      _ = p ⬝ᵥ p := (dot_sq p).symm
      _ = _ := patch_dot (L.equilibrium T) o g j t p
      _ ≤ (g/2) * (Real.sqrt 2 * size p * legLoss E b d m j) :=
        mul_le_mul_of_nonneg_left (((le_abs_self _).trans h).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hn))
          (by positivity)
      _ = _ := by ring
  change len (vec p) ≤ _
  rw [← size_eq]
  rcases (nonneg p).eq_or_lt with h0|h0
  · rw [← h0]
    positivity
  rw [sq] at hh
  exact le_of_mul_le_mul_left hh h0

theorem patch_estimate (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (he : Eom A o J g u) (hg : 0 ≤ g) (ht : 0 ≤ T) (hb : 0 ≤ b) (hbt : 2*b*T ≤ 1)
    (d : ℝ) (j : V) (hw : ∀ t, Bound (L.cols (L.eqm T) (sources o g u t)) m) :
    patchLoss (L.equilibrium T) o g j ≤ g * Real.sqrt 2 * legLoss E b d m j := by
  unfold patchLoss
  have h (t : Bool) := L.patch_half E ho hj he hg ht hb hbt d j t (hw _)
  linarith [h false,h true]

end Levels

end Kondo
