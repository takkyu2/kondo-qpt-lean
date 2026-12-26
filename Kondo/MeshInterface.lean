module

public import Kondo.MeshEvent
public import Kondo.MeshSlowSum
public import Kondo.TableGibbs

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {m n : ℕ} {dt T s : ℝ} {E : Levels (oneBody (cubeJ m))}

open Gas

def selectModes {V : Type} [Fintype V] {J : V → V → ℝ} {U : Matrix V V ℝ} {e : V → ℝ}
    (h : FreeModes J U e) : Levels (oneBody J) :=
  ⟨U,e,h.1,h.2.1,h.2.2⟩

theorem on_grid (E : Levels (oneBody (cubeJ m))) (ht : 0 < T) (hn : 0 < n) :
    onGrid (selectModes (to_free E)) T n = raw (rowStep T n) (actual E n (rowStep T n) T) := by
  funext x y
  have hd := step_pos ht hn
  have he : clock (rowStep T n) y < clock (rowStep T n) x ↔ y.1.val < x.1.val := by
    rw [clock,clock,mul_lt_mul_iff_left₀ hd,Nat.cast_lt]
  simp only [onGrid,freeGrid,he,raw,actual,modal,of_apply,Finset.sum_div,line,selectModes]
  refine sum_congr rfl fun k _ => ?_
  unfold clock
  field_simp

theorem step_limit (ht : 0 < T) : Tendsto (rowStep T) atTop (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_const_div_atTop_nhds_zero_nat (1/T),?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (step_pos ht hn).ne'

end Mesh

end Kondo
