module

public import Kondo.RadialSeries
public import Kondo.RadialMoment

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


variable {h s : ℝ}

def part (N n : ℕ) [NeZero N] (x y u v : ℂ) :=
  (3/2)*mom N (n+1)*var x y u v + 3*Reverse.delta N n*av x y u v

theorem part_nn (N n : ℕ) [NeZero N] (x y u v : ℂ) : 0 ≤ part N n x y u v := by
  unfold part
  have hv : 0 ≤ var x y u v := sub_nonneg.mpr (mean_le _ _ _)
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mom_nn _ _)) hv)
    (mul_nonneg (mul_nonneg (by norm_num) (delta_nn _ _)) (av_pos _ _ _ _))

def twinPart (N n : ℕ) [NeZero N] (x y u v : ℂ) :=
  part N n x y u v + part N n (conj y) (conj x) u v

theorem twinPart_nn (N n : ℕ) [NeZero N] (x y u v : ℂ) : 0 ≤ twinPart N n x y u v :=
  add_nonneg (part_nn _ _ _ _ _ _) (part_nn _ _ _ _ _ _)

theorem weighted_avg (hn : n+1 < N) (hu : ‖u‖=1) (hv : ‖v‖=1) {k : Torus N}
    (hk : u^2=root k.1) (hk' : v^2=root k.2) (x y : ℂ) :
    DOS.avg (fun j : Torus N => left u v j^n * twin x y (honeyF j) (honeyF (j+k))) =
      twinPart N n x y u v := by
  simp only [twinPart,part,← moment hn hu hv,DOS.avg,divided hu hv hk hk',mul_add,
    sum_add_distrib,add_div]

theorem lower_poly (hu : ‖u‖=1) (hv : ‖v‖=1) {k : Torus N}
    (hk : u^2=root k.1) (hk' : v^2=root k.2) (hs : 0 < s) (hh : 0 ≤ h)
    (hb : scatter 1 u v ≤ 2*h^2) (j : Torus N) (m : ℕ) :
    (∑ n ∈ range m, weight h n s * left u v j^n) *
      (den s (honeyF j)*den s (honeyF (j+k))) ≤ 1 := by
  have ht := denominator hu hv hk hk' hh hb j s
  have h1 := den_pos hs (honeyF j)
  have h2 := den_pos hs (honeyF (j+k))
  have he := polynomial hh (left_bounds hu hv j).1 (by linarith only [ht,h1,h2] :
    speed h*left u v j < width h s) m
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun n _ =>
    mul_nonneg (weight_nn hh n s) (pow_nonneg (left_bounds hu hv j).1 n))) he
  nlinarith only [sq_nonneg (den s (honeyF j)-den s (honeyF (j+k))),
    pow_le_pow_left₀ (by positivity) ht 2]

end Radial

end Kondo
