module

public import Kondo.CubicL
public import Kondo.CubicQpos
public import Kondo.ColdShift
public import Kondo.ColdCombine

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

open Diffusion

variable {a : ℝ} {ω : Op (Cube m) →ₗ[ℝ] ℝ}

def magnet (ω : Op (Cube m) →ₗ[ℝ] ℝ) (k : Cube m) := Readout.mass cubeColor ω (basis k)

def bill (w : Cube m → ℝ) (k : Cube m) := if k = 0 then 0 else w k*(0.4+42/Q k)

def low (w : Cube m → ℝ) (d a : ℝ) (k : Cube m) := w k * L d a k ^ 2

def box (m : ℕ) (g T : ℝ) := gibbs (H (ordering _) (cubeJ m) g 0) T false

def field (m : ℕ) (g T a : ℝ) :=
  scaled (H (ordering _) (cubeJ m) g 0) (ordering _) a g cubeColor (box m g T)


theorem mass_formula (hd : 0 < d) (hc : 0 < strength m d a) (k : Cube m) :
    mixed (shifted m d a * spin cubeColor ω) (basis k) (basis k) =
      strength m d a * L d a k * magnet ω k := by
  rw [shifted_mass hd,L,mul_div_cancel₀ _ hc.ne']
  rfl

theorem field_fit (hg : 0 < g) (ha : 0 < a) (hl : a ≤ 1/256)
    (hm : MixedLaw (ordering _) (cubeJ m) cubeColor g 0.094 11.6 (box m g T)) (i j : Cube m) :
    |field m g T a i j - (shifted m (g/20) a * spin cubeColor (box m g T)) i j| ≤ Cold.err g a :=
  Cold.shift_fit hg ha hl cube_symm (cube_bip m).1 hm i j

theorem bill_bound (hg : 0 < g) (ht : 0 < T) (ht' : T ≤ g^2/160)
    (ha : 0 < a) (hr : 1/(2*a)+48*a ≤ 701) (hc : 0.112 ≤ strength m (g/20) a)
    (hm : MixedLaw (ordering _) (cubeJ m) cubeColor g 0.094 11.6 (box m g T))
    (hs : Slab.thermal (ordering _) (cubeJ m) cubeColor (H (ordering _) (cubeJ m) g 0) a T)
    (hu : ∀ k : Cube m, |L (g/20) a k| ≤ 1) (k : Cube m) (hk : k ≠ 0) :
    L (g/20) a k * mixed (field m g T a) (basis k) (basis k) ≤
      strength m (g/20) a/2 * (L (g/20) a k ^ 2 * magnet (box m g T) k) + (0.4+42/Q k) := by
  have h1 : MixedLaw (ordering _) (cubeJ m) cubeColor g 0.094 11.6 (gibbs (H (ordering _) (cubeJ m) g 0) T false) := hm
  have h2 := Cold.mode (o := ordering (Cube m)) (J := cubeJ m) (η := cubeColor)
    (P := basis) (q := Q) (u := L (g/20) a k) cube_symm (cube_bip m).1 hg ht ht' ha hr hc h1 hs (near_eigen m) k
    (Q_pos hk) (hu k)
  unfold field magnet box
  exact h2

end Cubic

end Kondo
