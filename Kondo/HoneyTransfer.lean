module

public import Kondo.HoneyDistance
public import Kondo.PairStable

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

theorem honey_transfer (g : ℕ → ℝ) (hg : ∀ n, 0 < g n) (hg' : ∀ n, g n ≤ 1)
    (Y : ℕ → Bool × ℤ × ℤ → Bool × ℤ × ℤ → ℝ)
    (hY : ∀ n, SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) (g n) 0) (Y n))
    (W : Bool × ℤ × ℤ → Bool × ℤ × ℤ → ℝ)
    (hl : ∀ i j, Tendsto (fun n => Y n i j) atTop (𝓝 (W i j))) :
    ∃ (b : ℝ) (c : ℕ → ℝ), Tendsto c atTop (𝓝 b) ∧
      (∀ n, Tendsto (fun R => smear R (honeyCell (Y n)) 0) atTop (𝓝 (c n))) ∧
      (∀ n i, Tendsto (fun j => honeySign i * honeySign j * Y n i j) cofinite (𝓝 (c n))) ∧
      Tendsto (fun R => smear R (honeyCell W) 0) atTop (𝓝 b) ∧
      ∀ i, Tendsto (fun j => honeySign i * honeySign j * W i j) cofinite (𝓝 b) := by
  have hf := fun n => (hY n).form
  have hp (n : ℕ) : Plane.Periodic (Y n) :=
    ((honey_bulk (g n) 0 (hg n) le_rfl).2 _ (hY n)).2.2
  have ht : ∀ ε : ℝ, 0 < ε → ∃ K, ∀ n, Plane.CanTest (Plane.table (Y n)) ε K := by
    intro ε he
    obtain ⟨K,h⟩ := Pairing.common he
    exact ⟨K,fun n => h (g n) (hg n) (hg' n) _ (hY n)⟩
  have ha : Plane.Approx (Plane.table W) := by
    intro ε he
    obtain ⟨K,h⟩ := ht ε he
    exact ⟨K,Pairing.closed_tests hf hl h⟩
  obtain ⟨b,_,_,hb,hd,_⟩ := ha.transfer (Pairing.periodic hp hl) (Pairing.form hf hl)
  choose c hc using fun n => honey_distance (g n) (hg n) (hg' n) _ (hY n)
  have h := fun n => (hc n).2.2.1
  exact ⟨b,c,Plane.stable Y c h hl hb ht,h,fun n => (hc n).2.2.2.1,hb,hd⟩

end Kondo
