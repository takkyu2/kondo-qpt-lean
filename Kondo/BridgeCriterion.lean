module

public import Kondo.BridgeMesh
public import Kondo.CenterSharp
public import Kondo.CenterHalf
public import Kondo.HubCriterion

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

variable [Fintype V] {N : Type} [Fintype N]

theorem LinearRegime.criterion (d : LinearRegime g u) (k : Warm g dt β)
    (p : Propagators π F L 8192 (meshBand g) dt β) (hf : ∀ x, F x x = -(1/2))
    (l : Wick.Factor N (diagonalSpin L) (meshWidth g))
    (hj : ∀ x a, |J x a| ≤ dt*g/4)
    (he : ∀ q x, |w.field q x| ≤ dt*g^3)
    (hw : Law (dt*u) w) (hn : Noise.Gaussian (kernel (F-L)) 4) :
    ∃ c, Criterion c π (meshWidth g) (8*meshWidth g) (dt*u) w := by
  have raw := d.raw k p
  obtain ⟨K,D,hc⟩ := raw.stable
  have hs := d.small_rows k p K D
  obtain ⟨Q,hQ⟩ := make_ladder raw.nn raw.symm raw.jp hs.row raw.bp raw.sq
    (dt*g^3) (meshToll g) K D
  have ht := k.step
  have hb := d.budget (dt := dt) hQ hs (by
    change dt*g*(8192/dt) = _
    field_simp) rfl
  have hx (o : Bool) (x y : X) : |orientKernel (F-L) o x y| ≤ guardH F L x y := by
    cases o
    · exact le_add_of_nonneg_right (abs_nonneg _)
    exact le_add_of_nonneg_left (abs_nonneg _)
  have hj' (x : X) (i : Dir) : |J x i| ≤ dt*g :=
    (hj x i).trans (by linarith only [raw.jp])
  have hp := d.width
  refine ⟨⟨dt*g,dt*g^3,meshToll g,guardH F L,K,D⟩,
    ⟨?_,by positivity,by linarith,d.low k p⟩⟩
  intro Λ
  apply Half.sharp _ hb
  refine ⟨⟨⟨hc,hj',he,hx⟩,hw,hn,d.r1,hj,hs.interaction raw.nn⟩,?_⟩
  intro z
  have hl : |L z z| ≤ meshWidth g ^ 2 := by
    simpa only [diagonalSpin,↓reduceIte] using factor_entry l (z,false) (z,false)
  rw [Pi.sub_apply,Pi.sub_apply,hf,show -(-(1/2)-L z z)-1/2 = L z z by ring]
  exact hl.trans (pow_le_pow_left₀ hp.le (by unfold meshRad; linarith) _)

end Gas.Hub

end Kondo
