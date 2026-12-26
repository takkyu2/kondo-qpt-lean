module

public import Kondo.Solve
public import Kondo.Lattice

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V]

/-- A volume-independent insulating regime for arbitrary real symmetric
hopping with bounded absolute row sums, including both flux choices. -/
theorem uniform_both (o : V → ℕ) (J : V → V → ℝ) (g u z : ℝ)
    (ho : Function.Injective o) (hs : ∀ i j, J i j = J j i)
    (hz : ∀ i, (∑ j, |J i j|) ≤ z) (hz0 : 0 ≤ z)
    (hu : 0 ≤ u) (hg : 0 < g) (hbig : 155*z ≤ g) :
    let d := g - 45*z
    Insulator (H o J g u) d u ∧
    ∀ f : V → ℝ, ∀ ω, Ground (H o J g u) ω →
      ω (M f) = 0 ∧ 4*d*ω (M f * M f) ≤ g * ∑ i, f i^2 := by
  have hw := Factor.flat V
  have hr : (0:ℝ) ≤ 3/20 := by norm_num
  have hi := solve_gap ho hw hg hu hs (show 45*z < g by linarith)
    (compact_patch ho hw hr) ⟨0,patch_zero 1 o hr⟩ (fun _ h => h.1)
    (fun _ h _ k => patch_mid hw h k) (fun _ => coarse_patch ho hs hz hz0 hg hu hbig)
  exact ⟨hi,fun f _ h => gap_magnetic o J g hs hg.le hi f h⟩

theorem bonds_abs {D : Type} [Fintype D] (f : V → D → V) (w : V → D → ℝ)
    (i : V) (h : Function.Injective (f i)) (hw : ∀ a, (w i a)^2 = 1) :
    ∑ j : V, |bonds f w i j| = (Fintype.card D : ℝ) := by
  rw [← bonds_sq f w i h hw]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : ∃ a, f i a = j
  · obtain ⟨a,rfl⟩ := he
    rw [bonds_at f w i h, hw]
    exact (Real.sqrt_sq_eq_abs _).symm.trans (by rw [hw,Real.sqrt_one])
  push Not at he
  simp [bonds,he]

theorem honey_abs {L : ℕ} (i : Honey L) : ∑ j, |honeyJ L i j| = 3 := by
  simpa [honeyJ] using bonds_abs honeyStep (fun _ _ => 1) i (honey_inj i) (by simp)

theorem cube_abs {m : ℕ} (i : Cube m) : ∑ j, |cubeJ m i j| = 6 := by
  have h (d : Axis × Bool) : gauge i d.1 ^ 2 = 1 := by rw [sq, gauge_sq]
  simpa [cubeJ, Axis] using bonds_abs step (fun y d => gauge y d.1) i (cube_inj i) h

end Kondo
