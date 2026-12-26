module

public import Kondo.WickLeg
public import Kondo.WickPairing

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  (E : Levels (oneBody J)) {T : ℝ}

open Slab Growth

abbrev Point (V : Type) := ℝ × V × Bool
abbrev Leg (V : Type) := Bool × Point V

/-- Free two-time function with the normal-order prescription at a tie. -/
def green (T : ℝ) (x y : Point V) : ℝ :=
  if x.2.2 = y.2.2 then
    ∑ k, E.U x.2.1 k * E.U y.2.1 k * Real.exp ((y.1-x.1) * E.e k) *
      (if y.1 < x.1 then fermi T (-E.e k) else -fermi T (E.e k))
  else 0

def timed (o : V → ℕ) (J : V → V → ℝ) (x : Leg V) :=
  motion (kinetic o J) (orient x.1 (c o x.2.2.1 x.2.2.2)) x.2.1

def chargeLine (o : V → ℕ) (T : ℝ) (x : Leg V) : Op V :=
  ∑ k, (E.U x.2.2.1 k * Real.exp (-x.2.1 * freq x.1 (E.e k)) *
    fermi T (-freq x.1 (E.e k))) • orient x.1 (bandOp E o k x.2.2.2)

theorem timed_trace (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (x : Leg V) (Y : Op V) :
    gibbs (kinetic o J) T false (timed o J x * Y) =
    gibbs (kinetic o J) T false (anti (chargeLine E o T x) Y) := by
  have ha := kinetic_trans o J hj
  rw [timed,← orient_back E,motion_sum,Finset.sum_mul,map_sum,anti,chargeLine,Finset.sum_mul,
    Finset.mul_sum,← sum_add_distrib,map_sum]
  refine sum_congr rfl fun k _ => ?_
  have hh := orient_line (band_line E ho hj k x.2.2.2) ha x.1
  rw [motion_scale,hh.move ha,smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,
    hh.trace_left ha ht,smul_mul_assoc,mul_smul_comm,← smul_add,map_smul,anti]
  simp only [smul_eq_mul,mul_assoc]

/-- Ordered pairs have later time first. At a tie the creator goes first. -/
def Before (x y : Leg V) : Prop :=
  y.2.1 < x.2.1 ∨ (x.2.1 = y.2.1 ∧ (x.1 = true ∨ y.1 = false))

end Wick

end Kondo
