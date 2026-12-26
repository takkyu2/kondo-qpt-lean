module

public import Kondo.Multiplet

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo


/-- A rational majorant. All cost comparisons are checked in the real field. -/
def rt : ℝ := 1733/1000

theorem rt_ge : Real.sqrt 3 ≤ rt := by
  apply (Real.sqrt_le_iff).mpr
  norm_num [rt]

theorem rt_sq : 3 ≤ rt^2 := by norm_num [rt]
theorem rt_pos : 0 < rt := by norm_num [rt]

structure Tariff where
  z : ℝ
  x : ℝ
  y : ℝ
  rad : ℝ
  base : ℝ
  ell : ℝ
  beta : ℝ
  tangent : ℝ

namespace Tariff

variable (d : Tariff)

def q := Real.sqrt d.y
def c := 2*d.y/(9*d.z)
def r := d.rad-d.z*d.c
def b := (d.z-1)*d.c
def m := d.rad-d.c
def u (s : ℝ) := 1+s
def space (s : ℝ) := (1+s)^2+(d.rad-s)
def mixQ (s : ℝ) := (1+s+rt*d.x)/2
def single := d.mixQ d.m
def indie := (d.space d.m + 2*rt*d.x*(1+d.m)+3*d.x^2)/(4*d.y)
def disc := d.base*d.y-rt*d.x^2
def QQ (s : ℝ) := d.base - (d.m-s)/d.y
def costT := (3/4)*d.y/d.x^2
def slopeT := d.costT*((8/5)^2+2)/(2*(8/5))
def coeffT := d.costT/(6*(8/5))
def slopeQ := d.base*d.tangent/2
def coeffQ := d.base/(4*d.tangent)
def skipOne (s : ℝ) := s/2 + (d.rad-s)*(49/20) + s^2
def skipTwo (s : ℝ) := (d.rad-s+s^2/4)/d.y
def first (s : ℝ) := (d.space s-1+rt*d.x^2)/d.y
def bulk (s : ℝ) := 2*(s-d.b)*d.single + 2*d.b*d.mixQ s +
  (d.m-s)*d.ell+d.r*d.beta + d.c*d.first s + s^2*d.indie

structure Valid : Prop where
  hz : 1 ≤ d.z
  hx : 0 < d.x
  hy : 0 < d.y
  ht : 0 < d.tangent
  hr : 0 ≤ d.r
  hb : 0 ≤ d.beta
  hv : rt * d.x ≤ 1
  oneT : (3/4)*d.y/d.x ≤ d.single
  cross : 1/2 + rt*(1+d.m)/(2*d.x) ≤ d.ell
  disc_min : d.m ≤ d.disc
  disc_sq : d.space d.m ^ 2 + (2*d.x*(1+d.m))^2 ≤ d.disc^2
  disc_inc : 2*d.disc ≤ (d.space d.m + 1)*(1+d.m) + 4*d.x^2*2
  oneQT : 3/4*((1+d.m)/d.x + rt)/2 ≤ d.indie
  oneTT : 3/4*d.costT ≤ d.indie
  coarseT : (1+d.m)/d.x+rt ≤ 2*(12/5)
  coarseTT : d.costT ≤ 12/5
  lowT : d.ell ≤ d.slopeT + d.coeffT
  lowQ : d.ell ≤ d.slopeQ + d.coeffQ
  highT : d.z*(d.slopeT + d.coeffT - d.ell)+2*d.coeffT ≤ d.z*d.beta
  highQ : d.z*(d.slopeQ + d.coeffQ - d.ell)+d.coeffQ ≤ d.z*d.beta
  skipQ : (1+d.m)^2+d.x^2 ≤ (49/20*d.y)^2
  skipT : rt/(2*d.x) ≤ 49/20
  skipPair : (1+d.m+rt*d.x)/(4*d.y) ≤ 1
  skipMix : (3/4)/(2*d.x) ≤ 1
  bound0 : d.bulk d.b ≤ (9/2)*d.r
  bound1 : d.bulk d.m ≤ (9/2)*d.r
  boundT : d.y/d.x + d.m*(12/5)+d.skipOne d.m ≤ 59/20
  indie_max : d.indie ≤ 39/20
  boundQ : d.single+d.rad*(49/20)+d.m^2 ≤ (59/20)*(3/4)
  boundTT : rt*d.y/d.x^2+(d.rad+d.m^2/4)/d.y ≤ (59/20)*2
  boundTQ : d.ell+(d.rad+d.m^2/4)/d.y ≤ (59/20)*(1+3/4)
  boundQQ : d.base+d.skipTwo d.m ≤ (59/20)*(3/4+3/4)

def honey : Tariff := ⟨3,450/1000,595/1000,384/1000,4288/1000,3128/1000,396/1000,910/1000⟩
def cube : Tariff := ⟨6,453/1000,587/1000,360/1000,4322/1000,3150/1000,207/1000,906/1000⟩

set_option maxHeartbeats 1200000 in
theorem honey_valid : honey.Valid := by
  constructor <;>
    norm_num [bulk,first,skipOne,skipTwo,slopeQ,slopeT,coeffT,coeffQ,costT,
      disc,indie,single,mixQ,space,b,m,r,c,rt,honey]

set_option maxHeartbeats 1200000 in
theorem cube_valid : cube.Valid := by
  constructor <;>
    norm_num [bulk,first,skipOne,skipTwo,slopeQ,slopeT,coeffT,coeffQ,costT,
      disc,indie,single,mixQ,space,b,m,r,c,rt,cube]

end Tariff

end Kondo
