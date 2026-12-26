module

public import Kondo.RippleMoment
public import Kondo.RepMixed
public import Kondo.CrossLaw
public import Kondo.DemandMeasure

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluctuation

open Kondo.Flow

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {A B : Op V} {g u T h s δ : ℝ} {m : ℕ}

open Kondo.Gas.Hub

def Region (g u T : ℝ) : Prop :=
  (u = 0 ∧ 0 < g ∧ g ≤ 1/2^62 ∧ 2^51*g^2 ≤ T) ∨
    (0 < g ∧ g ≤ 1/2^72 ∧ 0 ≤ u ∧ u ≤ g/8 ∧ 2^59*g^2 ≤ T)

theorem Region.calm (d : Region g u T) :
    ∃ σ δ, 2^30*g ≤ δ ∧ Calm g u T σ δ := by
  rcases d with ⟨rfl,hg,hl,ht⟩|⟨hg,hl,hu,hu',ht⟩
  · exact ⟨_,_,le_rfl,calm_pure hg hl ht⟩
  have k : LinearRegime g u := ⟨hg,hl,hu,hu'⟩
  exact ⟨meshBand g,meshToll g,by unfold meshToll;linarith only [hg],k.calm ht⟩

theorem Region.temperature (d : Region g u T) : g^2 ≤ T := by
  rcases d with ⟨_,_,_,ht⟩|⟨_,_,_,_,ht⟩ <;> linarith only [ht,sq_nonneg g]

theorem Region.slow (d : Region g u T) (m : ℕ) (ht : 0 < T) (ht' : T ≤ g/40) :
    let A := H (ordering _) (cubeJ m) g u
    ∀ f, dirichlet A (gibbs A T false) (M f) ≤ 0.094*g^2 * ∑ i, f i^2 := by
  rcases d with ⟨rfl,hg,hl,_⟩|⟨hg,hl,hu,hu',_⟩
  · exact ((cube_response m g hg (hl.trans (by norm_num))).2 T ht ht').2.2.1
  exact ((Rep.cube m hg hl hu hu').mixed (ordering_injective _) cube_symm
    (cube_bip m) ht ht').2.1

theorem Region.energy (d : Region g u T) {f : Cube m → ℝ} (hp : ∀ i, f i*f i = 1) :
    let A := H (ordering _) (cubeJ m) g u
    dirichlet A (gibbs A T false) (M f) ≤ 10*T*(Fintype.card (Cube m):ℝ) := by
  obtain ⟨_,_,_,k⟩ := d.calm
  intro A
  have hn := Cubic.volume m
  have he : (∑ i : Cube m, f i ^ 2) = (Fintype.card (Cube m):ℝ) := by
    simp [sq,hp]
  by_cases h : T ≤ g/40
  · have hh := d.slow m k.temp h f
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by
      linarith only [d.temperature,sq_nonneg g]) hn.le)
  have hw : State (gibbs A T false) := FilterSpin.grand_state (H_trans _ _ _ _ cube_symm) k.temp
  have hh := f_sum_bound (ordering _) (cubeJ m) g u f k.pos.le hw
  rw [he] at hh
  unfold dirichlet A at *
  norm_num only [Nat.cast_ofNat]
  linarith only [hh,mul_le_mul_of_nonneg_right (not_le.mp h).le hn.le]

end Fluctuation

end Kondo
