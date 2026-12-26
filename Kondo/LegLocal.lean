module

public import Kondo.Quiet

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {T b d m : ℝ}

namespace Levels

variable (L : Levels A) (E : Levels (oneBody J))

theorem half_size {B : Op V} {t : Bool} (h : Quiet o t B) (ho : Function.Injective o)
    (w : Weights (Config V)) (i : V) :
    size (L.amp w (B * c o i t)) = 1/2 := by
  apply (sq_eq_sq₀ (nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
  rw [size_anti,h.gram ho,map_smul,smul_eq_mul,avg_one]
  norm_num

theorem quiet_leg {B : Op V} {t : Bool} (h : Quiet o t B) (hz : L.equilibrium T B = 0)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (he : Eom A o J g u)
    (ht : 0 ≤ T) (hb : 0 ≤ b) (hbt : 2*b*T ≤ 1) (d : ℝ) (i : V)
    (hw : Bound (L.cols (L.eqm T) (sources o g u t)) m) :
    |L.equilibrium T (atSite i ((lower t)ᵀ * lower t) * B)| ≤ legLoss E b d m i := by
  have hx (j : V) : L.equilibrium T (anti (B * c o i t)ᵀ (c o j t)) = 0 := by
    rw [h.anti ho]
    split <;> simp [hz]
  have hl := L.one_sided E ho hj he ht hb hbt d i t hw _ hx
  rw [L.half_size h ho,transpose_mul,h.sym,mul_assoc,h.idle,← mul_assoc,pair_here] at hl
  have hh : Real.sqrt 2 * (1/2) ≤ 1 := by
    nlinarith [Real.sq_sqrt zero_le_two]
  exact hl.trans (mul_le_of_le_one_left (legLoss_nn E hb hw.1 d i) hh)

theorem leg_z (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (he : Eom A o J g u) (hs : total V plus * A = A * total V plus)
    (ht : 0 ≤ T) (hb : 0 ≤ b) (hbt : 2*b*T ≤ 1) (d : ℝ) (i j : V)
    (hw : ∀ t, Bound (L.cols (L.eqm T) (sources o g u t)) m) :
    |crossed (L.equilibrium T) i j| ≤ legLoss E b d m i := by
  have hh (t : Bool) : |occupationSpin (L.equilibrium T) i j t| ≤ legLoss E b d m i :=
    L.quiet_leg E (quiet_z o j t) (L.mean_z T hs j) ho hj he ht hb hbt d i (hw t)
  have h1 := abs_le.mp (hh false)
  have h2 := abs_le.mp (hh true)
  have ha := cross_eq (L.equilibrium T) i j
  rw [abs_le]
  constructor <;> linarith

theorem leg_q (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (he : Eom A o J g u) (hs : total V plus * A = A * total V plus)
    {η : V → ℝ} (hp : bipartite J η) (hq : weighted η pairUp * A = A * weighted η pairUp)
    (ht : 0 ≤ T) (hb : 0 ≤ b) (hbt : 2*b*T ≤ 1) (d : ℝ) (i : V)
    (hw : ∀ t, Bound (L.cols (L.eqm T) (sources o g u t)) m) :
    |L.equilibrium T (Q i) - 1/2| ≤ 2 * legLoss E b d m i := by
  have hn := L.mean_n T hp hq hs i
  have hh := L.quiet_leg E (quiet_n o i) hn ho hj he ht hb hbt d i (hw true)
  have h1 : L.equilibrium T 1 = 1 := L.avg_one _
  rw [← lift_mul,nn_charge,lift_add,lift_sub,lift_smul,lift_smul,lift_smul,lift_one,
    map_add,map_sub,map_smul,map_smul,map_smul,hn,h1,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    abs_le] at hh
  rw [Q,abs_le]
  constructor <;> linarith

end Levels

end Kondo
