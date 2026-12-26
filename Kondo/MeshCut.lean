module

public import Kondo.MeshBounds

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

def cut (Ω : Matrix I I ℝ) (s : ℝ) := s^2 • green Ω s
def low (Ω C : Matrix I I ℝ) (s : ℝ) := cut Ω s * (cut Ω s * C)

theorem Frame.cut_le (p : Frame Ω D H dt β) (hs : 0 < s) : schur (cut Ω s) ≤ 1 := by
  rw [cut,schur_scale,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (p.soft hs) (sq_nonneg _)).trans_eq (by field_simp)

theorem Frame.low_le (p : Frame Ω D H dt β) (h : Ready D H C dt)
    (hb : 0 < β) (hs : 0 < s) : schur (low Ω C s) ≤ 8064*β := by
  exact (schur_prod (p.cut_le hs) (schur_prod (p.cut_le hs) (p.full h hb))).trans_eq (by ring)

theorem Frame.high_le (p : Frame Ω D H dt β) (h : Ready D H C dt) (hs : 0 < s) :
    schur (C - low Ω C s) ≤ 336/s := by
  have he : C - cut Ω s * C = green Ω s * (Ω*C) := by
    rw [cut,smul_mul_assoc,sub_eq_iff_eq_add]
    exact p.expand _ hs
  have hf : C - low Ω C s = C - cut Ω s * C + cut Ω s * (C - cut Ω s * C) := by
    rw [low,mul_sub]
    abel
  rw [hf,he]
  exact (schur_add _ _).trans ((add_le_add (p.bulk h hs)
    (schur_prod (p.cut_le hs) (p.bulk h hs))).trans_eq (by ring))

end Mesh

end Kondo
