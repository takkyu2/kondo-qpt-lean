module

public import Kondo.HotCosts
public import Kondo.HotRay
public import Kondo.ProbePoint
public import Kondo.BareCost

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Hot

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X Y B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m n : ℕ}
  {S R : Finset V} {i j : V}

open Slab Pulse

structure Region (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u T h : ℝ)
    : Prop extends Mild o J g u where
  color : ∀ i, η i * η i = 1
  high : 512 ≤ T
  pos : 0 ≤ h
  smallField : h ≤ 1

def gap (A B : Op V) (T : ℝ) := gibbs (A+B) T false - gibbs A T false

theorem Region.symm (l : Region o J η g u T h) :
    (H o J g u+bias η h)ᵀ = H o J g u+bias η h := by
  rw [transpose_add,H_trans _ _ _ _ l.sym,bias,transpose_smul,M_trans]

theorem Region.costBoth (l : Region o J η g u T h) :
    LocalCost o (H o J g u+bias η h) 14 :=
  (l.toMild.cost.add (cost_bias l.inj l.color l.pos)).mono (by linarith [l.smallField])

theorem Region.state (l : Region o J η g u T h) :
    State (gibbs (H o J g u+bias η h) T false) :=
  FilterSpin.grand_state l.symm (by linarith [l.high])

theorem Region.state0 (l : Region o J η g u T h) :
    State (gibbs (H o J g u) T false) :=
  FilterSpin.grand_state (H_trans _ _ _ _ l.sym) (by linarith [l.high])

theorem tail_bound {f : ℕ → ℝ} {a z : ℝ} (hf : HasSum f z)
    (hb : ∀ n, |f n| ≤ a * (1/8)^n) : |z-f 0| ≤ a / 7 := by
  have hs := (hasSum_nat_add_iff' 1).mpr hf
  have ht := (hasSum_nat_add_iff' 1).mpr
    ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)).mul_left a)
  simp only [sum_range_one,pow_zero,mul_one] at hs ht
  exact (test_series (fun n => hb (n+1)) hs ht).trans_eq (by ring)

end Hot

end Kondo
