module

public import Kondo.RippleTemperature

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L : X → X → ℝ} {g u dt β T σ δ a b r h η : ℝ}
  {c : Rates X V} {s : Spins π} {f₀ f : Obs X} {w : BaseResponse J F L}
  {i : V} {z : List X}

theorem Calm.raw (d : Calm g u T σ δ) (hd : 0 < dt)
    (p : Propagators π F L 8192 σ dt (1/T)) :
    Raw π (guardH F L) (dt*g) (dt*(δ*T/128)) δ (8192/dt)
      (8192*σ + 8*(8192*σ)) := by
  have hg := d.pos
  have ht := d.temp
  have hs := d.spos
  have hδ := d.dpos
  refine ⟨by positivity,by positivity,by positivity,hδ,by positivity,?_,
    fun x y => add_nonneg (abs_nonneg _) (abs_nonneg _),fun x => ?_,
    fun x i => ?_,?_,fun x => ?_,fun i => ?_,fun i => ?_⟩
  · ext x y
    simp [guardH,add_comm]
  · have hr : 0 ≤ ∑ y, guardH F L x y := by
      refine sum_nonneg fun y _ => ?_
      exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith only [p.high x,mul_le_mul_of_nonneg_right d.scale (mul_nonneg hd.le hr)]
  · rw [le_div_iff₀ hd,mul_comm]
    exact p.pin x i
  · exact Eq.trans_le (by field_simp) d.floor
  · rw [le_div_iff₀ hd,mul_comm]
    exact p.sq x
  · rw [min_eq_right d.cap]
    refine Eq.trans_le ?_ ((div_le_iff₀ ht).mpr d.small)
    rw [div_eq_mul_one_div _ T,← p.mesh i]
    ring
  · refine Eq.trans_le ?_ ((div_le_iff₀ ht).mpr (d.loop.trans_eq (by ring)))
    rw [div_eq_mul_one_div _ T,← p.mesh i]
    field_simp

theorem Calm.low_norm (d : Calm g u T σ δ)
    (p : Propagators π F L 8192 σ dt (1/T)) (o : Bool) (x : X) :
    48*(dt*g)*(8192*σ + 8*(8192*σ))*δ*(∑ y, |orientKernel L o x y|) ≤ 8*(8192*σ)/4 := by
  have hg := d.pos
  have hδ := d.dpos
  have hs := d.spos
  have he := mul_le_mul_of_nonneg_left (p.low o x) (show 0 ≤ 432*g*δ by positivity)
  have hh : 432*g*δ*(dt*∑ y, |orientKernel L o x y|) ≤ 2 := by
    refine he.trans ?_
    rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_iff₀ d.temp]
    exact d.low
  linarith only [mul_le_mul_of_nonneg_left hh hs.le]

end Gas.Hub

end Kondo
