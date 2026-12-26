module

public import Kondo.BlochGram

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reef

open Real DOS Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


/-- Normalized costs in units of 1/10000 of the off-site row sum. -/
def leading (s : ℝ) := 1450-2*529+(s-1)*30+(5-3*s)*90+(4-4*s)*46
def trailing (s : ℝ) := 529-2*30+(s-1)*90+2*46
def aim (u : ℝ) := (12800-7300*u)*u
def margin (s t : ℝ) :=
  3*(1450+529+2*30+2*90+46)+114*(9-s)+53*(6*s-2*t)-aim (1-s/9)

def length2 (s t : ℝ) :=
  leading s^2*s+trailing s^2*s^2+46^2*s^4 +
    2*leading s*(trailing s+46*s)*t+2*46*trailing s*(2*t^2-s^3)

def slack (s t : ℝ) := margin s t ^ 2 - length2 s t

def lower (s : ℝ) := (s^2+18*s-27)/8
def upper (r : ℝ) := 27*r^3

theorem chord {s t l h : ℝ} (hs : 0 ≤ s) (hl : l ≤ t) (hh : t ≤ h)
    (ha : 0 ≤ slack s l) (hb : 0 ≤ slack s h) : 0 ≤ slack s t := by
  rcases (hl.trans hh).eq_or_lt with e|e
  · exact (hl.antisymm (hh.trans_eq e.symm)) ▸ ha
  have hx : 0 ≤ 4*(46*trailing s-53^2) := by unfold trailing; linarith
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr e)
  rw [show (h-l)*slack s t =
       (h-t)*slack s l+(t-l)*slack s h +
       (h-l)*(h-t)*(t-l)*(4*(46*trailing s-53^2)) by
    unfold slack margin length2
    ring]
  have a := sub_nonneg.mpr hl
  have b := sub_nonneg.mpr hh
  have c := sub_nonneg.mpr e.le
  positivity

end Reef

end Kondo
