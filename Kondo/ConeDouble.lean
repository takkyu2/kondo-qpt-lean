module

public import Kondo.ConeView
public import Kondo.DuoJoint

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

theorem physical_defect (o : V → ℕ) (J : V → V → ℝ) (g u a : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0)
    (hu : 0 ≤ u) (hg : 0 ≤ g) (hb : 3*g/4+u/2 ≤ 1)
    (hw : ∀ i j, J i j ≠ 0 → 1 ≤ |J i j|) (hz : ∀ i, ∑ j, |J i j| ≤ 6)
    (ha : 0 < a) (hl : a ≤ 1/512) :
    let A := H o J g u
    let M := ordering (Label V)
    (∀ i, ∑ j, fare J i j ≤ 2) ∧
    ∀ i j : Label V, Cap (twoGram (-A) (leg o) M (a/2) i j -
      oneGram (-A) (leg o) M (a/2) i * oneGram (-A) (leg o) M (a/2) j)
      (4*(a/2)^4 * fare J i.1 j.1) := by
  obtain ⟨hr,hm,hc⟩ := short_anti o J g u ho hj hd hu hg hb hw hz
  have ht := half_pos ha
  have he : a/2 ≤ 1/1024 := by linarith
  have h1 := view_control (H_trans o J g u hj) o ht.le he hc
  have h2 (i : Label V) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      Cap (moving (-H o J g u) (leg o) (a/2) i s) (21/20) := by
    rw [moving_eq]
    apply hm
    rw [abs_neg,abs_of_nonneg (mul_nonneg hs.1 ht.le)]
    exact (mul_le_of_le_one_left ht.le hs.2).trans he
  refine ⟨hr,?_⟩
  intro i j
  exact gram_defect (ordering_injective _) ht.le (h2 i) (h2 j) (h1 i j)
    (by rw [fare_sym hj];exact h1 j i)

end Pulse

end Kondo
