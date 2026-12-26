module

public import Kondo.GramFieldSum
public import Kondo.GramScore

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

theorem sum_defect (o : V → ℕ) (J : V → V → ℝ) (g u a : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0)
    (hu : 0 ≤ u) (hg : 0 ≤ g) (hb : 3*g/4+u/2 ≤ 1)
    (hw : ∀ i j, J i j ≠ 0 → 1 ≤ |J i j|) (hz : ∀ i, ∑ j, |J i j| ≤ 6)
    (ha : 0 < a) (hl : a ≤ 1/512) (f : V → ℝ) :
    let A := H o J g u
    let M := ordering (Label V)
    let w := strengths ((a^2)⁻¹ • f)
    Cap (quadraticGram (-A) (leg o) M (a/2) w -
      (1/2:ℝ) • (linearGram (-A) (leg o) M (a/2) w)^2)
      (4 * ∑ i, (f i)^2) := by
  obtain ⟨hr,hf⟩ := physical_defect o J g u a ho hj hd hu hg hb hw hz ha hl
  have hc := gram_budget (fun i j : Label V => fare J i.1 j.1)
    (fun _ _ => fare_sym hj _ _) (fun _ _ => fare_nn _ _) (label_total J hr)
    (strengths ((a^2)⁻¹ • f)) hf
  rw [label_weight] at hc
  exact hc.mono (le_of_eq (by field_simp;ring))

end Pulse

end Kondo
