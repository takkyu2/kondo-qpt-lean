module

public import Kondo.SquareLimit
public import Kondo.SquarePoint
public import Kondo.CubeThermalScale

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Kondo.Flow

/-- The field may vary from site to site. At fixed couplings and temperature
the normalized square vanishes for every sequence of bounded real profiles
in both ensembles. -/
theorem cube_curie_bound (g u T : ℝ)
    (h : (u = 0 ∧ 0 < g ∧ g ≤ 1/2^62 ∧ 2^51*g^2 ≤ T) ∨
      (0 < g ∧ g ≤ 1/2^72 ∧ 0 ≤ u ∧ u ≤ g/8 ∧ 2^59*g^2 ≤ T)) :
    cubeMagnetization g u T = 0 ∧
    (∀ (m : ℕ) (f : Cube m → ℝ), (∀ i, |f i| ≤ 1) →
      let A := H (ordering _) (cubeJ m) g u
      gibbs A T false (M f*M f) ≤ 1024*(Fintype.card (Cube m):ℝ) ∧
      ∀ b : ℝ, 0 < b → b ≤ 2^23*g*T → ∀ i : Cube m,
        |gibbs (A-b • M f) T false (atSite i locZ)| ≤ 256*b/T) ∧
    (∀ᶠ m : ℕ in Filter.atTop, ∀ (c : Bool) (f : Cube m → ℝ), (∀ i, |f i| ≤ 1) →
      let n := (Fintype.card (Cube m):ℝ)
      let A := H (ordering _) (cubeJ m) g u
      gibbs A T c (M f*M f) ≤ 6*(1024+g/T)*n*(1+Real.log (n+1))) ∧
    ∀ (c : Bool) (f : ∀ m, Cube m → ℝ), (∀ m i, |f m i| ≤ 1) →
      Filter.Tendsto (fun m => gibbs (H (ordering _) (cubeJ m) g u) T c
        (M (f m)*M (f m)) / (Fintype.card (Cube m):ℝ)^2) Filter.atTop (𝓝 0) := by
  have d : Fluctuation.Region g u T := h
  obtain ⟨_,_,_,k⟩ := d.calm
  refine ⟨k.zero,?_,d.all,d.limit⟩
  intro m f hf
  exact ⟨Fluctuation.corners (d.state m false) (fun _ => d.grand m) f hf,
    fun _ => d.point hf⟩

/-- A smaller uniform prefactor on the weak-exchange interval at zero
Hubbard coupling. -/
theorem cube_thermal_sharp (g : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^62) :
    (∀ T : ℝ, 2^51*g^2 ≤ T → cubeMagnetization g 0 T = 0) ∧
    cubeTc g 0 ∈ Set.Icc (g^2/160) (2^51*g^2) := by
  have hu (T : ℝ) (ht : 2^51*g^2 ≤ T) :=
    (cube_curie_bound g (0:ℝ) T (.inl ⟨rfl,hg,hl,ht⟩)).1
  have h : 0 < g^2/160 := by positivity
  exact ⟨hu,ordered_boundary h (lt_of_lt_of_le (by norm_num) (Tiling.ordered hg hl h le_rfl)) hu⟩

end Kondo
