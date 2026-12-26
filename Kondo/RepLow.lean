module

public import Kondo.RepBill

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Rep

open Kondo.Flow

open Kondo.Cubic Diffusion

variable {m : ℕ} {g u T a ℓ : ℝ} {w : Cube m → ℝ}

theorem Region.integrate (h : Region (cubeJ m) g u ℓ)
    (ht : 0 < T) (ht' : T ≤ g^2/160) (ha : Cell T a)
    (hc : 0.112 ≤ strength m (g/20) a) (hu : a/8 ≤ kernel m (g/20) 0)
    (h0 : w 0 = 1) (hn : ∀ k, 0 ≤ w k) (hw : Cold.Stable basis w) :
    let t := magnet (thermal m g u T)
    let c := strength m (g/20) a
    c/2 * (∑ k, Cubic.low w (g/20) a k*t k) ≤ c/2*t 0 + (∑ k, Cubic.bill w k) +
      (Fintype.card (Cube m) : ℝ)*(2*0.00000592) := by
  have hg := h.pos
  have hd := h.mid.1
  have hc' : 0 < strength m (g/20) a := by linarith
  obtain ⟨v,hv,he⟩ := L_prob hd hu hc'
  have hl' : Cold.Stable basis (@L m (g/20) a) := he.symm ▸ hv.stable
  have hv' : ∀ k : Cube m, |L (g/20) a k| ≤ 1 := he.symm ▸ hv.bound
  have hb := Cold.combine (t := magnet (thermal m g u T)) (p := fun k => 0.4+42/Cubic.Q k)
    (P := basis) (w := w) (u := L (g/20) a) (h.shift ht ht' ha) (by norm_num) (mass_formula hd hc')
    0 (L_zero hc') h0 hn (Cold.Stable.mul (near_eigen m) hw hl') (zero_stable m)
    (h.bill ht ht' ha hc hv')
  intro t c
  unfold t c Cubic.low Cubic.bill
  exact hb

end Rep

end Kondo
