module

public import Kondo.PairPeriod
public import Kondo.PairShort

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pairing

open Plane

variable {L : ℕ} {g u a k ε : ℝ} {d : Axis}
  {I D V : Type} [Fintype I] [Fintype D] [Fintype V] {p : I → V} {q : D → V}

open Growth
variable {ω : Op (Honey L) →ₗ[ℝ] ℝ}

theorem diff_mix (X Y : V → Op V) (ρ : Op V →ₗ[ℝ] ℝ) (r : ℝ) (i j : V) :
    mixed (fun z => r • (X z - Y z)) ρ i j = r * (mixed X ρ i j - mixed Y ρ i j) := by
  simp only [mixed,smul_mul_assoc,sub_mul,map_smul,smul_eq_mul,map_sub]

theorem covariance (hg : 0 < g) (hg' : g ≤ 1) (ha : 0 < a) (hl : a ≤ 1/512)
    (hw : Ground (H (ordering _) (honeyJ L) g 0) ω) : Periodic (raw (Z L g a) ω) := by
  have hp := time_shift (honey_mild (ordering_injective _) hg.le le_rfl
    (by linarith) ha (by linarith)) hg hw
  have hq := time_shift (honey_mild (ordering_injective _) hg.le le_rfl (by linarith)
    (show 0 < 2*a by positivity) (by linarith)) hg hw
  have he (i j : Site) : raw (Z L g a) ω i j =
      8/(a*g) * (raw (Y L g (2*a)) ω i j - raw (Y L g a) ω i j) := by
    rw [short_def]
    exact diff_mix _ _ _ _ _ _
  intro x i j
  rw [he,he,Y,Y,hp x i j,hq x i j]

theorem reported (hg : 0 < g) (hg' : g ≤ 1) (ha : 0 < a) (hl : a ≤ 1/512)
    (d : Axis) (c : Bool) (x : Pt) (s t : Finset Pt) (α β : Pt → ℝ)
    (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ ω, Ground (H (ordering _) (honeyJ L) g 0) ω →
      weight d c x s t α β (table (raw (Z L g a) ω)) ^ 2 ≤
        (amp a)^2 * (∑ i ∈ s, (α i)^2) * (∑ j ∈ t, (β j)^2) + (256/(a*g)^2)*ε := by
  let α' : ↥s → ℝ := fun i => α i
  let β' : ↥t → ℝ := fun i => β i
  filter_upwards [late hg hg' ha hl (size_pos α' β') he,left_inj d x s,right_inj c t]
    with L hh hp hq ω hw
  obtain ⟨hd,h1,h2⟩ := hh ω hw
  have h' := short_est α' β' hp hq (d := d)
    (fun r i => fold_edge L d x i.val r) hg ha hl h1 h2 hd
  rw [weight_eq _ _ _ _ _ _ _ (covariance hg hg' ha hl hw),mul_pow,
    show honeySign (c,0)^2 = 1 by cases c <;> norm_num [honeySign],one_mul,
    ← sum_attach s (fun i => (α i)^2),← sum_attach t (fun i => (β i)^2)]
  exact h'

end Pairing

end Kondo
