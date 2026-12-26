module

public import Kondo.CubicBox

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

theorem integrate (hg : 0 < g) (ht : 0 < T) (ht' : T ≤ g^2/160)
    (ha : 0 < a) (hl : a ≤ 1/256) (hr : 1/(2*a)+48*a ≤ 701)
    (hc : 0.112 ≤ strength m (g/20) a) (hu : a/8 ≤ kernel m (g/20) 0)
    (hm : MixedLaw (ordering _) (cubeJ m) cubeColor g 0.094 11.6 (box m g T))
    (hs : Slab.thermal (ordering _) (cubeJ m) cubeColor (H (ordering _) (cubeJ m) g 0) a T)
    (h0 : w 0 = 1) (hn : ∀ k, 0 ≤ w k) (hw : Cold.Stable basis w) :
    let t := magnet (box m g T)
    let c := strength m (g/20) a
    c/2 * (∑ k, low w (g/20) a k*t k) ≤ c/2*t 0 + (∑ k, bill w k) +
      (Fintype.card (Cube m) : ℝ)*(2*Cold.err g a) := by
  have hd : 0 < g/20 := by positivity
  have hc' : 0 < strength m (g/20) a := by linarith
  obtain ⟨v,hv,he⟩ := L_prob hd hu hc'
  have hl' : Cold.Stable basis (@L m (g/20) a) := he.symm ▸ hv.stable
  have hv' : ∀ k : Cube m, |L (g/20) a k| ≤ 1 := he.symm ▸ hv.bound
  have hx : 0 ≤ Cold.err g a := by unfold Cold.err exchangeErrorScale; positivity
  have hb := Cold.combine (t := magnet (box m g T)) (p := fun k => 0.4+42/Q k)
    (P := basis) (w := w) (u := L (g/20) a) (field_fit hg ha hl hm) hx (mass_formula hd hc') 0 (L_zero hc') h0 hn
    (Cold.Stable.mul (near_eigen m) hw hl') (zero_stable m)
    (bill_bound hg ht ht' ha hr hc hm hs hv')
  intro t c
  unfold t c low bill
  exact hb

end Cubic

end Kondo
