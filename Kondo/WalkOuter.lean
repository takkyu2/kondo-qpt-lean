module

public import Kondo.WalkPoint
public import Kondo.WalkThin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Diffusion

open Real Trinomial

variable {V : Type} [Fintype V] [DecidableEq V] {J K : V → V → ℝ} {η f v w : V → ℝ}
  {T B P X Y : Matrix V V ℝ} {o : V → ℕ} {ω : Op V →ₗ[ℝ] ℝ}
  {a g C D ε k e r s t c : ℝ} {n m L : ℕ} {i j : V}

open Plane
variable {W : Site → Site → ℝ} {φ : ℕ → ℕ}
  {ρ : ∀ L, Op (Honey L) →ₗ[ℝ] ℝ} {b : ℝ}

theorem eventual_end (hg : 0 < g) (hl : g ≤ 1/2^22) (hb : 0 ≤ b) (hε : 0 < ε)
    (hφ : StrictMono φ)
    (hρ : ∀ L, Ground (H (ordering _) (honeyJ L) g 0) (ρ L))
    (hw : ∀ i j, Tendsto (fun l => zz (ρ (φ l)) (honeyMod (φ l) i) (honeyMod (φ l) j))
      atTop (𝓝 (W i j))) (ht : Tendsto (fun j => honeySign origin*honeySign j*W origin j)
      cofinite (𝓝 b)) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ l in atTop,
      corr (walk (φ l)) (freeK (honeyJ (φ l)) (g/20)) honeyColor (ρ (φ l)) (2*n) ≤ b+ε := by
  obtain ⟨S,hs⟩ := away (half_pos hε) ht
  obtain ⟨M,hM⟩ := exists_nat_gt (80000/g)
  filter_upwards [rare S.card (half_pos hε)] with n hn
  filter_upwards [outside hφ hρ hw S hs (2*(2*n)),hφ.tendsto_atTop.eventually
    (eventually_ge_atTop (max M (2*n)))] with l hh hL
  have hv : 80000 ≤ ((φ l:ℝ)+3)*g := by
    rw [← div_le_iff₀ hg]
    have h : (M:ℝ) ≤ φ l := Nat.cast_le.mpr ((le_max_left _ _).trans hL)
    linarith
  have hD := (honey_dimer (φ l) g hg hl hv).2.1
  have hd : 0 < Infra.count (freeK (honeyJ (φ l)) (g/20)) :=
    div_pos (lt_of_lt_of_le (by positivity) hD) (by positivity)
  have h := honey_graph (φ l)
  have hx := (hρ (φ l)).1.1
  have hk := regulate (honey_shell (φ l)) (by positivity : 0 < g/20) hd
  refine (terminal hx honeyColor hk h.sym (translate_free (by positivity)).commute n).trans ?_
  rw [fixed_point hg (hρ _)]
  have hu := reach_max h (n := 2*n) (honey_return (by omega)) (honeyOrigin (φ l))
  refine (split_avg (pow_mem h.prob _) hu (fun j => thin hx j _) (by positivity) hh).trans ?_
  have hc : ((S.image (honeyMod (φ l))).card:ℝ) ≤ S.card := Nat.cast_le.mpr card_image_le
  linarith only [hn,mul_le_mul_of_nonneg_right hc (div_nonneg (back_nn (2*n))
    (by norm_num : (0:ℝ) ≤ 4))]

end Diffusion

end Kondo
