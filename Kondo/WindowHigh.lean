module

public import Kondo.WindowRow
public import Kondo.WindowLoad
public import Kondo.WindowAverage
public import Kondo.InterpMinor

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Window

open Kondo.Cubic DOS Real Routes CWalk
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ} {u w f : Cube m → ℝ}

variable {ω : Op (Cube m) →ₗ[ℝ] ℝ} {g T : ℝ}

def MeasureBound (ω : Op (Cube m) →ₗ[ℝ] ℝ) (g T E : ℝ) : Prop :=
  let d := g/20
  let e := energy (kernel m d)
  ∀ (x f v : Cube m → ℝ),
    (∀ k, x k ≤ e k * (f k*v k-(f k*v k)^2/2)-T/g^2/2*f k^2) →
    (∀ i, ∑ j, |Interpolate.coeff basis x i j| ≤ 100) →
    ∑ k, x k * magnet ω k ≤
      ∑ k, (f k^2/8 * Readout.load (freeK (cubeJ m) d) cubeColor ω (basis k) +
        e k * v k^2/2) + E

theorem high {E : ℝ} (h : Size m (g/20)) (hg : 0 < g) (ht : T ≤ g^2/160)
    (ha : a ≤ 1/1400) (hw : State ω) (hs : ∀ i j, 0 ≤ cubeColor i*cubeColor j*zz ω i j)
    (hl : (∑ k, low screen (g/20) a k*magnet ω k) ≤
        magnet ω 0 + 0.00058*(Fintype.card (Cube m):ℝ))
    (hm : MeasureBound ω g T E)
    (he : E ≤ off m (g/20) * stepSize * 0.0009 * (Fintype.card (Cube m):ℝ)) :
    0.0004 * (Fintype.card (Cube m):ℝ) ≤ magnet ω 0 := by
  have hb : T/g^2/2 ≤ 1/320 := by
    rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
    linarith only [ht]
  obtain ⟨f,v,hf,hv,hc⟩ := choose_modes h ha hb
  apply separate h ((near_eigen m).parseval hw (cube_bip m).1) hl
  have hh := hm _ f v hv (row h ha)
  rw [sum_add_distrib] at hh
  exact hh.trans (add_le_add (add_le_add (load_bound h hf hs) (sum_fee h hc)) he)

end Window

end Kondo
