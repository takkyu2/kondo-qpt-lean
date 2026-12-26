module

public import Kondo.CubicGrid
public import Kondo.CubicLow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Cubic

open DOS Real
open scoped ComplexConjugate

variable {m n N : ℕ} {d s x y g T : ℝ} {K : Cube m → Cube m → ℝ}
  {w f v : Cube m → ℝ}

variable {a : ℝ}

theorem infrared (hm : 10^64 ≤ m) (hg : 0 < g) (hl : g ≤ 1/2^62)
    (ht : 0 < T) (ht' : T ≤ g^2/160) (ha : Cell T a)
    (hk : 0.1121 ≤ total (kernel m (g/20))) :
    let t := magnet (box m g T)
    (∑ k, low screen (g/20) a k * t k) ≤ t 0 + 0.000575*(Fintype.card (Cube m):ℝ) := by
  have hc : 0.112 ≤ strength m (g/20) a := by
    unfold strength
    linarith [ha.small]
  have hu : a/8 ≤ kernel m (g/20) 0 :=
    le_trans (by linarith [ha.small]) (Dimer.cube_self m (by positivity) (by linarith) 0)
  have hh : MixedLaw (ordering _) (cubeJ m) cubeColor g 0.094 11.6 (box m g T) :=
    (cube_response m g hg (hl.trans (by norm_num))).2 T ht (range_T hg hl ht')
  have hs := warm_cell m hg hl ha
  have hz : screen (0 : Cube m) = 1 := by rw [screen,walk_zero,one_pow]
  have hn (k : Cube m) : 0 ≤ screen k := pow_nonneg (walk_bound k).1 _
  have he := integrate hg ht ht' ha.pos (by linarith [ha.small]) ha.cap hc hu hh hs hz hn
    (walk_stable m length)
  exact price hm hg hl ha.pos.le ha.small hc he

end Cubic

end Kondo
