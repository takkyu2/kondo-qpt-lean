module

public import Kondo.Magnet

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

def honeySign (x : Bool × ℤ × ℤ) : ℝ := if x.1 then -1 else 1

def cubeSign (x : Axis → ℤ) : ℝ :=
  ∏ a, if (x a : ZMod 2) = 0 then (1:ℝ) else -1

def honeyShift (x : ℤ × ℤ) (i : Bool × ℤ × ℤ) := (i.1,i.2 + x)

theorem cubeSign_mod (m : ℕ) (i : Axis → ℤ) :
    cubeColor (cubeMod m i) = cubeSign i := by
  let f := ZMod.castHom (show 2 ∣ 4*m+6 by omega) (ZMod 2)
  have he (t : Period m) : stagger t = if f t = 0 then 1 else -1 := by
    have hc : f t = (t.val : ZMod 2) := by rw [← map_natCast f,ZMod.natCast_zmod_val]
    simp only [stagger,hc,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  simp only [cubeColor,cubeSign,cubeMod,he,map_intCast]

def honeySlide {L : ℕ} (x : Honey L) : Motion (honeyJ L) :=
  signedBondMotion honeyStep (fun _ _ => 1) (centerHoney x) (Equiv.refl _) (fun _ => 1)
    (by simp) (center_step x) (by simp)

theorem honey_slide_mod (L : ℕ) (x : ℤ × ℤ) (i : Bool × ℤ × ℤ) :
    (honeySlide (honeyMod L (false,-x))).site (honeyMod L i) =
      honeyMod L (honeyShift x i) := by
  simp [honeySlide,signedBondMotion,honeyMod,honeyShift,centerHoney]

theorem cube_slide_mod (m : ℕ) (x i : Axis → ℤ) :
    (cubeMotion (cubeMod m (-x)) false (Equiv.refl _)).site (cubeMod m i) =
      cubeMod m (i+x) := by
  ext a
  simp [cubeMotion,signedBondMotion,cubeMod,refocus,move]

theorem honey_bulk (g u : ℝ) (hg : 0 < g) (hu : 0 ≤ u) :
    let K := fun L => H (ordering _) (honeyJ L) g u
    (∃ W, SpinLimit Honey honeyMod K W) ∧
    ∀ W, SpinLimit Honey honeyMod K W → SpinForm W ∧
      (∀ i j, 0 ≤ honeySign i * honeySign j * W i j) ∧
      ∀ x i j, W (honeyShift x i) (honeyShift x j) = W i j := by
  intro K
  refine ⟨spin_limit_exists _ _,fun W h => ⟨h.form,?_,?_⟩⟩
  · apply h.sign
    intro L ρ hρ i j
    exact ((honey_finite L g u hg hu).2 ρ hρ).2 (honeyMod L i) (honeyMod L j) |>.1
  intro x
  apply h.shift
  intro L ρ hρ i j
  rw [← honey_slide_mod,← honey_slide_mod]
  exact (honey_finite L g u hg hu).moves (ordering_injective _) hρ _ _ _

theorem cube_bulk (g u : ℝ) (hg : 0 < g) (hu : 0 ≤ u) :
    let K := fun m => H (ordering _) (cubeJ m) g u
    (∃ W, SpinLimit Cube cubeMod K W) ∧
    ∀ W, SpinLimit Cube cubeMod K W → SpinForm W ∧
      (∀ i j, 0 ≤ cubeSign i * cubeSign j * W i j) ∧
      ∀ x i j, W (i+x) (j+x) = W i j := by
  intro K
  refine ⟨spin_limit_exists _ _,fun W h => ⟨h.form,?_,?_⟩⟩
  · apply h.sign
    intro m ρ hρ i j
    rw [← cubeSign_mod m i,← cubeSign_mod m j]
    exact ((cube_finite m g u hg hu).2 ρ hρ).2 _ _ |>.1
  intro x
  apply h.shift (fun i => i+x)
  intro m ρ hρ i j
  rw [← cube_slide_mod,← cube_slide_mod]
  exact (cube_finite m g u hg hu).moves (ordering_injective _) hρ _ _ _

end Kondo
