module

public import Kondo.WarmLaw
public import Kondo.CubeMixed

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

variable {V : Type} [Fintype V]

def Slab.thermal (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (A : Op V)
    (a T : ℝ) : Prop :=
    let ω := gibbs A T false
    ∀ (f : V → ℝ) (B : Op V), Bᵀ = B →
    let Y := ∑ i, (η i * ∑ j, J i j ^ 2 * (f i - f j)) • Slab.slab A o a i
    let E := dirichlet A ω B + ((2:ℕ):ℝ)*T*ω (B^2)
    0 ≤ E ∧ ω (Y*B)^2 ≤ (1/(((2:ℕ):ℝ)*a)+((48:ℕ):ℝ)*a) *
      ((∑ i, ∑ j, (J i j*(f i-f j))^2)/((2:ℕ):ℝ)) * E

namespace Warm

open Pulse

variable {P : ℝ → Op V} {A B C D X Y N : Op V}
  {o : V → ℕ} {η : V → ℝ} {n m k : ℕ} {a b c d u v x y τ T : ℝ}

open Mirror

theorem edges_ir {J : V → V → ℝ} {g : ℝ}
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0)
    (hu : 0 ≤ u) (hg : 0 < g) (hb : 3*g/4+u/2 ≤ 1)
    (hw : ∀ i j, J i j ≠ 0 → 1 ≤ |J i j|) (hz : ∀ i, ∑ j, |J i j| ≤ 6)
    (ha : 0 < a) (hl : a ≤ 1/512) (hp : (n+1:ℝ)*a*T = 1)
    (law : FiniteLaw (H o J g u) η)
    (he : ∀ i, η i*η i = 1) (hL : ∀ i, ∑ j, J i j ^ 2 ≤ 6)
    (hz' : ∀ f : V → ℝ, let Z := slabTrace o J g u a (n+1)
      (Z (twist J η f))^2 ≤ Real.exp ((↑(n+1:ℕ):ℝ)/a^2 * edges J f / 2) * (Z 0)^2) :
    Slab.thermal o J η (H o J g u) a T := by
  simp only [Slab.thermal,Nat.cast_ofNat]
  intro f B hB
  have hA := H_trans o J g u hj
  have hc := slab_defect o J g u a ho hj hd hu hg.le hb hw hz ha hl (twist J η f)
  have hs := susceptibility o hA law ha hp (twist J η f) hc
    (scaled (J := J) η a o (H o J g u) n hz' f) hB
  exact ⟨hs.1,hs.2.trans (ir_price ha (twist_cost he hL f) hs.1)⟩

end Warm

end Kondo
