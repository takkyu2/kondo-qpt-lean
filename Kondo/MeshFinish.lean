module

public import Kondo.MeshInterface
public import Kondo.MeshFree
public import Kondo.TableCube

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

theorem uniform_cube (ht : 0 < T) (hs : 0 < s) (m : ℕ) :
    FreeBound (cubeJ m) 8192 s T := by
  obtain ⟨E⟩ := Levels.exists_of_symm (spatial_sym m)
  refine ⟨selectModes (to_free E),?_⟩
  filter_upwards [eventually_gt_atTop 0,(step_limit ht).eventually (fine_grid E ht)]
    with n hn h
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [on_grid E ht hn]
  exact split_cube ht (step_pos ht hn) (step_exact T hn) hs h.1
    (h.2 n (step_pos ht hn) (step_exact T hn))

theorem upper {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (ht : 2^84*g^2 ≤ T) :
    cubeMagnetization g 0 T = 0 := by
  have hp : 0 < T := lt_of_lt_of_le (by positivity) ht
  apply no_order hg hg' (by norm_num : (1:ℝ) ≤ 8192) hp
  · exact le_trans (le_of_eq (by unfold ceiling;norm_num)) ht
  exact uniform_cube hp (by unfold Gas.band;positivity)

end Mesh

end Kondo
