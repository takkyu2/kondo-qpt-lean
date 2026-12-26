module

public import Kondo.CubicPrice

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

structure Cell (T a : ℝ) : Prop where
  grid : ∃ n : ℕ, (n+1:ℝ)*a*T = 1
  pos : 0 < a
  small : a ≤ 1/1400
  cap : 1/(2*a)+48*a ≤ 701

theorem choose (ht : 0 < T) (ht' : T ≤ 1) : ∃ a, Cell T a := by
  obtain ⟨n,a,hn,ha,hu⟩ := Warm.grid ht 1400 (by norm_num)
  have hp : 0 < a := (by positivity : (0:ℝ) < 1/(1400+T)).trans_le ha
  refine ⟨a,⟨n,hn⟩,hp,hu,?_⟩
  have hr := one_div_le_one_div_of_le (by positivity) ha
  rw [one_div_one_div] at hr
  rw [show 1/(2*a) = 1/a/2 from by ring]
  linarith only [hr,hu,ht']

theorem warm_cell {a : ℝ} (m : ℕ) (hg : 0 < g) (hl : g ≤ 1/2^62) (ha : Cell T a) :
    Slab.thermal (ordering _) (cubeJ m) cubeColor (H (ordering _) (cubeJ m) g 0) a T := by
  obtain ⟨n,hn⟩ := ha.grid
  exact cube_thermal_mixed m n g 0 a T hg le_rfl (by norm_num at hl; linarith) ha.pos
    (by linarith [ha.small]) hn

end Cubic

end Kondo
