module

public import Kondo.QuartPiece
public import Kondo.TableDerivative

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ}
variable {η : V → ℝ} {g u h dt : ℝ} {n : ℕ} {E : Levels (oneBody J)}
  {L : Slot V n → Slot V n → ℝ}

variable (η : V → ℝ) (g u h : ℝ)

@[simp] theorem onsite_zero (i : V) : onsite 0 i = 1 := by simp [onsite]

@[simp] theorem factor_zero (i : V) : factor η g u h 0 i = 1 := by simp [factor]

theorem onsite_deriv (i : V) :
    HasDerivAt (fun t => onsite (t*u) i) ((u/2) • (1-Q i)) 0 := by
  have hu := ((hasDerivAt_id' (0:ℝ)).mul_const u).div_const 2
  simpa [onsite] using! (((hu.smul_const (1-Q i)).const_add (1:Op V)).add
    ((hu.pow 2).smul_const (occ i false * occ i true)))

theorem factor_deriv (i : V) :
    HasDerivAt (fun t => factor η g u h t i) (tangent η g u h i) 0 := by
  have hh := ((hasDerivAt_id' (0:ℝ)).mul_const h).mul_const (η i)
  have hg := ((hasDerivAt_id' (0:ℝ)).mul_const g).neg
  have hu := onsite_deriv u i
  simpa [factor,tangent] using! hu.add
    ((hh.smul (hu.mul_const (atSite i locZ))).add (hg.smul_const (atSite i exchange)))

theorem generic_rows (z : List V) :
    backwards (factor η g u h 0) z = 1 ∧
    HasDerivAt (fun t => backwards (factor η g u h t) z) (z.map (tangent η g u h)).sum 0 := by
  induction z with
  | nil =>
    exact ⟨by simp [backwards],by simpa [backwards] using! hasDerivAt_const (0:ℝ) (1:Op V)⟩
  | cons x z ih =>
    refine ⟨by rw [backwards_cons,ih.1,factor_zero,one_mul],?_⟩
    simp only [List.map_cons,List.sum_cons,backwards_cons]
    simpa [ih.1,add_comm] using! ih.2.mul (factor_deriv η g u h x)

@[simp] theorem piece_zero : piece η g u h 0 = 1 := (generic_rows η g u h _).1

theorem piece_deriv :
    HasDerivAt (piece η g u h) (∑ i, tangent η g u h i) 0 := by
  have he : ((siteList V).map (tangent η g u h)).sum = ∑ i, tangent η g u h i := by
    rw [← List.sum_toFinset _ (show (siteList V).Nodup from nodup_toList _)]
    simp [siteList]
  rw [← he]
  exact (generic_rows η g u h _).2

end Gas.Hub

end Kondo
