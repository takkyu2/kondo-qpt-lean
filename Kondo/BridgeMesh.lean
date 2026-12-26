module

public import Kondo.BridgeScale

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype X] {π : X → V} {c : Rates X V}
  {H Q : Matrix X X ℝ} {j h δ B r u b dt g β T : ℝ}
  {P : X → Routes X} {K : X → X → ℝ} {D : V → V → ℝ}
  {F L : X → X → ℝ} {J : X → Dir → ℝ} {w : BaseResponse J F L}

structure Warm (g dt β : ℝ) : Prop where
  step : 0 < dt
  temp : 0 < β
  small : 2^59*g^2*β ≤ 1

theorem LinearRegime.small_rows (d : LinearRegime g u) (k : Warm g dt β)
    (p : Propagators π F L 8192 (meshBand g) dt β) (K D) :
    SmallRows (⟨dt*g,dt*g^3,meshToll g,guardH F L,K,D⟩ : Rates X V) (dt*u) := by
  refine ⟨fun x => ?_,?_⟩
  · have he := p.high x
    unfold meshBand at he
    change dt*g*_ ≤ _
    linarith only [he]
  change |dt*u| ≤ dt*g/8
  rw [abs_of_nonneg (mul_nonneg k.step.le d.nn)]
  linarith only [mul_le_mul_of_nonneg_left d.size k.step.le]

theorem LinearRegime.diagonal (d : LinearRegime g u) (k : Warm g dt β) :
    2*β*(g^3 + 24*g*meshRad g^2) ≤ min 1 (meshToll g)/16 := by
  have he : meshToll g ≤ 1 := by unfold meshToll;linarith only [d.cap]
  rw [min_eq_right he]
  have hh := mul_le_mul_of_nonneg_left k.small d.pos.le
  unfold meshRad meshWidth meshBand meshToll
  linarith only [hh,d.pos]

theorem LinearRegime.low (d : LinearRegime g u) (k : Warm g dt β)
    (p : Propagators π F L 8192 (meshBand g) dt β) (o : Bool) (x : X) :
    48*(dt*g)*meshRad g*meshToll g*(∑ y, |orientKernel L o x y|) ≤ 8*meshWidth g/4 := by
  have hw := d.width
  have he := mul_le_mul_of_nonneg_left (p.low o x) (sq_nonneg g)
  have hh : 432*g*meshToll g*(dt*∑ y, |orientKernel L o x y|) ≤ 2 := by
    unfold meshToll
    linarith only [he,k.small,mul_nonneg (sq_nonneg g) k.temp.le]
  unfold meshRad
  linarith only [mul_le_mul_of_nonneg_left hh hw.le]

theorem LinearRegime.raw (d : LinearRegime g u) (k : Warm g dt β)
    (p : Propagators π F L 8192 (meshBand g) dt β) :
    Raw π (guardH F L) (dt*g) (dt*g^3) (meshToll g) (8192/dt) (meshRad g) := by
  have hg := d.pos
  have ht := k.step
  have hw := d.width
  refine ⟨by unfold meshRad; positivity,by positivity,by positivity,by unfold meshToll; positivity,
    by positivity,?_,fun x y => add_nonneg (abs_nonneg _) (abs_nonneg _),fun x => ?_,
    fun x i => ?_,?_,fun x => ?_,fun i => ?_,fun i => ?_⟩
  · ext x y
    simp [guardH,add_comm]
  · have he := p.high x
    unfold meshBand at he
    linarith only [he]
  · rw [le_div_iff₀ ht,mul_comm]
    exact p.pin x i
  · unfold meshToll
    field_simp
    norm_num
  · rw [le_div_iff₀ ht,mul_comm]
    exact p.sq x
  · refine Eq.trans_le ?_ (d.diagonal k)
    rw [← p.mesh i]
    ring
  · have he : 576*(dt*g)^2*(slots π i).card*(8192/dt) = 576*(8192*g^2*β) := by
      rw [← p.mesh i]
      field_simp
    rw [he]
    linarith only [k.small]

end Gas.Hub

end Kondo
