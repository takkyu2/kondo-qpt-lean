module

public import Kondo.MeshFrame

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {I : Type} [Fintype I] [DecidableEq I] {Ω D H C : Matrix I I ℝ}
  {s dt β : ℝ}

/-- Only two bounded combinations of the discretized covariance enter the
spatial estimates. Both are checked in one-body modes. -/
structure Ready (D H C : Matrix I I ℝ) (dt : ℝ) : Prop where
  source : schur ((D+H)*C) ≤ 2
  remainder : schur (dt • (D*C)) ≤ 1

theorem Frame.bulk (p : Frame Ω D H dt β) (h : Ready D H C dt) (hs : 0 < s) :
    schur (green Ω s * (Ω*C)) ≤ 168/s := by
  rw [p.identity C,mul_add,← mul_assoc,← mul_assoc (green Ω s) Dᵀ,mul_add]
  refine (schur_add _ _).trans ?_
  have ha := (schur_add _ _).trans (add_le_add (p.temp hs) (p.space hs))
  exact (add_le_add (schur_prod ha h.source)
    (schur_prod (p.temp hs) (schur_prod p.hop h.remainder))).trans_eq (by ring)

theorem Frame.full (p : Frame Ω D H dt β) (h : Ready D H C dt) (hb : 0 < β) :
    schur C ≤ 8064*β := by
  let a := 1/(24*β)
  have ha : 0 < a := by unfold a;positivity
  have hr := (schur_add _ _).trans (add_le_add (p.bulk h ha)
    (le_refl (schur (a^2 • (green Ω a * C)))))
  rw [← p.expand C ha,schur_scale,abs_of_nonneg (sq_nonneg _)] at hr
  have hc := schur_prod (p.gap ha) (le_refl (schur C))
  have hl := hr.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hc (sq_nonneg _)))
  rw [show 168/a = 4032*β by unfold a;field_simp;ring,
    show a^2*(12*β/a*schur C) = schur C/2 by unfold a;field_simp;ring] at hl
  linarith only [hl]

end Mesh

end Kondo
