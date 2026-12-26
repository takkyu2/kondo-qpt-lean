module

public import Kondo.CeilParameters

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {X V : Type} [Fintype X] {π : X → V} {F L : X → X → ℝ}
  {g B σ dt β : ℝ} {J : X → Dir → ℝ} {u : Response J F L}

theorem Range.raw (k : Range g B dt β) (p : Propagators π F L B (band B g) dt β) :
    Raw π (guardH F L) (dt*g) (dt*g^3) (band B g) (B/dt)
      (width B g + 8*width B g) := by
  have hb := k.B0
  have hg := k.g0
  have ht := k.step
  have hw := k.width_pos
  refine ⟨by positivity,by positivity,by positivity,k.band_pos,by positivity,?_,
    fun x y => add_nonneg (abs_nonneg _) (abs_nonneg _),fun x => ?_,
    fun x i => ?_,?_,fun x => ?_,fun i => ?_,fun i => ?_⟩
  · ext x y
    simp [guardH,add_comm]
  · have he := p.high x
    unfold band at he
    apply le_of_mul_le_mul_left _ hb
    linarith only [he,hb]
  · rw [le_div_iff₀ ht,mul_comm]
    exact p.pin x i
  · unfold band
    field_simp
    norm_num
  · rw [le_div_iff₀ ht,mul_comm]
    exact p.sq x
  · refine Eq.trans_le ?_ k.diagonal
    rw [← p.mesh i]
    ring
  · have hp := k.bound (n := 1) (by decide)
    have he : 576*(dt*g)^2*(slots π i).card*(B/dt) = 576*(B^1 * g^2 * β) := by
      rw [← p.mesh i]
      field_simp
    rw [he]
    linarith only [hp]

theorem Range.low (k : Range g B dt β) (p : Propagators π F L B (band B g) dt β)
    (o : Bool) (x : X) :
    48*(dt*g)*(width B g + 8*width B g)*band B g *
        (∑ y, |orientKernel L o x y|) ≤ 8*width B g/4 := by
  have hw := k.width_pos
  have hg := k.g0
  have hd := k.band_pos
  have he := mul_le_mul_of_nonneg_left (p.low o x)
    (show 0 ≤ 432*g*band B g from by positivity)
  have hh := k.bound (n := 2) (by decide)
  have hm : 432*g*band B g*(dt*∑ y, |orientKernel L o x y|) ≤ 2 := by
    refine he.trans ?_
    unfold band
    linarith only [hh]
  linarith only [mul_le_mul_of_nonneg_left hm hw.le]

end Gas

end Kondo
