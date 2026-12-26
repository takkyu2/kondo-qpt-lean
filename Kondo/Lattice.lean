module

public import Kondo.Weight
public import Kondo.Flux

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

private theorem weight_threshold {V : Type} [Fintype V] [Nonempty V]
    {o : V → ℕ} {J : V → V → ℝ} {g u z n : ℝ} {ω : Op V →ₗ[ℝ] ℝ}
    (ho : Function.Injective o)
    (hj : ∀ i, J i i = 0) (hs : ∀ i j, J i j = J j i)
    (hr : ∀ i, (∑ j, J i j ^ 2) ≤ z) (hg : 0 < g) (hu : 0 ≤ u)
    (hz : 27*z ≤ g^2) (hn : 1 ≤ n) (hnz : n*(27*z) ≤ g^2)
    (hω : Ground (H o J g u) ω) :
    13*n/(13*n+1) ≤ meanSinglet ω ∧
      meanChargeSq ω + meanTriplet ω + u/g * meanChargeSq ω ≤ 1/(13*n+1) := by
  have h := hω.1.1
  have hn0 : 0 < n := by linarith
  have h1 := mul_le_mul_of_nonneg_left
    (ground_budget o J g u z ho hj hs hr hg hz hω) hn0.le
  have h2 := mul_le_mul_of_nonneg_right hnz h.pm
  have h3 := congrArg (fun x : ℝ => x*g^2) h.means
  have h4 : 0 ≤ (13*n/2-1)*(g*u*meanChargeSq ω) :=
    mul_nonneg (by linarith) (mul_nonneg (by positivity) h.qm)
  have hc : meanChargeSq ω + meanTriplet ω + u/g * meanChargeSq ω ≤ 1/(13*n+1) := by
    apply le_of_mul_le_mul_left _ (show 0 < (13*n+1)*g^2 by positivity)
    field_simp
    apply le_of_mul_le_mul_left _ hg
    linarith
  have h5 : 0 ≤ u/g * meanChargeSq ω := mul_nonneg (by positivity) h.qm
  refine ⟨?_, hc⟩
  have he : 13*n/(13*n+1) = 1-1/(13*n+1) := by field_simp; ring
  rw [he]
  linarith [h.means]

theorem honey_strong (L : ℕ) (g u : ℝ) (hg : 9 ≤ g) (hu : 0 ≤ u)
    (ω : Op (Honey L) →ₗ[ℝ] ℝ)
    (hw : Ground (H (ordering _) (honeyJ L) g u) ω) :
    13/14 ≤ meanSinglet ω ∧
    meanChargeSq ω + meanTriplet ω + u/g * meanChargeSq ω ≤ 1/14 ∧
    -(27/(13*g)) ≤ ω (H (ordering _) (honeyJ L) g u) / Fintype.card (Honey L) + 3*g/4 ∧
    ω (H (ordering _) (honeyJ L) g u) / Fintype.card (Honey L) + 3*g/4 ≤ 0 := by
  have hp : 0 < g := by linarith
  have hz : 27*3 ≤ g^2 := by nlinarith
  have ha := weight_threshold (n := 1) (z := 3) (ordering_injective _) honey_zero honey_symm
    (fun i => (honey_sq i).le) hp hu hz le_rfl (by simpa using hz) hw
  have hb := strong_energy _ _ _ _ 3 (ordering_injective _) honey_zero honey_symm
    (fun i => (honey_sq i).le) hp hu hz hw
  norm_num at ha hb ⊢
  exact ⟨ha.1, ha.2, hb⟩

theorem cube_strong (m : ℕ) (g u : ℝ) (hg : 18 ≤ g) (hu : 0 ≤ u)
    (ω : Op (Cube m) →ₗ[ℝ] ℝ)
    (hw : Ground (H (ordering _) (cubeJ m) g u) ω) :
    26/27 ≤ meanSinglet ω ∧
    meanChargeSq ω + meanTriplet ω + u/g * meanChargeSq ω ≤ 1/27 ∧
    -(54/(13*g)) ≤ ω (H (ordering _) (cubeJ m) g u) / Fintype.card (Cube m) + 3*g/4 ∧
    ω (H (ordering _) (cubeJ m) g u) / Fintype.card (Cube m) + 3*g/4 ≤ 0 := by
  have hp : 0 < g := by linarith
  have hz : 27*6 ≤ g^2 := by nlinarith
  have ha := weight_threshold (n := 2) (z := 6) (ordering_injective _) cube_zero cube_symm
    (fun i => (cube_sq i).le) hp hu hz (by norm_num) (by nlinarith) hw
  have hb := strong_energy _ _ _ _ 6 (ordering_injective _) cube_zero cube_symm
    (fun i => (cube_sq i).le) hp hu hz hw
  norm_num at ha hb ⊢
  exact ⟨ha.1, ha.2, hb⟩

end Kondo
