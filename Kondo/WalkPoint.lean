module

public import Kondo.WalkFoot
public import Kondo.WalkEqual
public import Kondo.WalkOutside
public import Kondo.WalkStop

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

theorem point (_hφ : StrictMono φ)
    (hρ : ∀ L, Ground (H (ordering _) (honeyJ L) g 0) (ρ L))
    (hl : ∀ i j, Tendsto (fun l => zz (ρ (φ l)) (honeyMod (φ l) i) (honeyMod (φ l) j))
      atTop (𝓝 (W i j))) (x : Site) :
    Tendsto (fun l => spin honeyColor (ρ (φ l)) (honeyMod (φ l) x) (honeyOrigin (φ l))) atTop
      (𝓝 (honeySign origin*honeySign x*W origin x)) := by
  apply ((hl origin x).const_mul (honeySign origin*honeySign x)).congr'
  refine Eventually.of_forall fun l => ?_
  dsimp only
  erw [(hρ (φ l)).1.1.spin_form.2.1,cast_origin,mul_comm (honeySign origin)]
  rfl

theorem away (hε : 0 < ε)
    (hb : Tendsto (fun j => honeySign origin*honeySign j*W origin j) cofinite (𝓝 b)) :
    ∃ S : Finset Site, ∀ j ∉ S, honeySign origin*honeySign j*W origin j < b+ε := by
  have hh := hb.eventually (gt_mem_nhds (show b < b+ε by linarith))
  let S := {j | honeySign origin*honeySign j*W origin j < b+ε}ᶜ
  have h : Set.Finite S := mem_cofinite.mp hh
  refine ⟨h.toFinset,fun j hj => ?_⟩
  simpa [S] using hj

theorem outside (hφ : StrictMono φ)
    (hρ : ∀ L, Ground (H (ordering _) (honeyJ L) g 0) (ρ L))
    (hl : ∀ i j, Tendsto (fun l => zz (ρ (φ l)) (honeyMod (φ l) i) (honeyMod (φ l) j))
      atTop (𝓝 (W i j))) (S : Finset Site)
    (he : ∀ j ∉ S, honeySign origin*honeySign j*W origin j < b) (n : ℕ) :
    ∀ᶠ l in atTop, ∀ j ∉ S.image (honeyMod (φ l)), (walk (φ l)^n) (honeyOrigin (φ l)) j ≠ 0 →
      spin honeyColor (ρ (φ l)) j (honeyOrigin (φ l)) ≤ b := by
  obtain ⟨U,hU⟩ := footprint n
  have ht := (Filter.eventually_all_finset (U \ S)).mpr fun x hx =>
    (point hφ hρ hl x).eventually (gt_mem_nhds (he x (mem_sdiff.mp hx).2))
  filter_upwards [ht] with l hh j hj h
  obtain ⟨x,hx,rfl⟩ := hU (φ l) j h
  exact (hh x (mem_sdiff.mpr ⟨hx,fun hm => hj (mem_image_of_mem _ hm)⟩)).le

end Diffusion

end Kondo
