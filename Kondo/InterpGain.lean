module

public import Kondo.InterpSymm
public import Kondo.ModeCost

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Interpolate

open Thermo Kondo.Path Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K R : V → V → ℝ} {η : V → ℝ}
  {A B D X Y : Op V} {ω : Op V →ₗ[ℝ] ℝ}
  {g u a b c d r s t T ℓ : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

open FilterSpin
variable {I : Type} [Fintype I] {F G : I → V → ℝ}

def form (R : V → V → ℝ) (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) :=
  ∑ i, ∑ j, R i j*(η i*η j*zz ω i j)

def Test (K R : V → V → ℝ) (η : V → ℝ) (F G : I → V → ℝ) (t : ℝ) :=
  ∀ ω : Op V →ₗ[ℝ] ℝ, form R η ω =
    ω (Readout.gain K η F G) - t/2*ω (budget η F)

def adjusted (K R : V → V → ℝ) (η : V → ℝ) (F : I → V → ℝ) (i j : V) :=
  K j i + (2/3:ℝ)*(R j i - K j i*(1-Real.exp (-Readout.spread F η j i/8)))

theorem measured (hk : ∀ i j, K i j = K j i) (hh : Test K R η F G t) :
    Matches (adjusted K R η F) η (tuned K η F G t) := by
  intro ω hi
  rw [tuned,map_add,map_sub,map_smul,smul_eq_mul,Readout.energy_change hk hi]
  rw [show ∀ x y z p : ℝ, x+y-z+p = x+y-(z-p) by intros; ring,← hh ω]
  simp only [rkky,map_sum,map_smul,smul_eq_mul,hi.pair,pairWeight,Readout.damage,form,
    adjusted,← sum_add_distrib,← sum_sub_distrib,Nat.cast_ofNat]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hk j i]
  ring

omit [Fintype V] in
theorem row_abs (hp : ∀ i, η i*η i = 1) (K : V → V → ℝ) (i j : V) :
    |pairWeight K η i j| = |K j i|/2 := by
  have hs (i : V) : |η i| = 1 := by
    rw [← Real.sqrt_sq_eq_abs,sq,hp,Real.sqrt_one]
  rw [pairWeight,abs_div,abs_neg,abs_mul,abs_mul,hs,hs,one_mul,one_mul]
  norm_num

omit [Fintype V] in
theorem adjusted_abs {i j : V} (hk : 0 ≤ K i j) (F : I → V → ℝ) (η : V → ℝ) (R : V → V → ℝ) :
    |adjusted K R η F j i| ≤ K i j + (2/3:ℝ)*|R i j| := by
  have hs : 0 ≤ Readout.spread F η i j := sum_nonneg fun _ _ => sq_nonneg _
  have he := Real.exp_le_one_iff.mpr (show -Readout.spread F η i j/8 ≤ 0 by linarith)
  have h1 := mul_le_mul_of_nonneg_left he hk
  have h2 := mul_nonneg hk (Real.exp_pos (-Readout.spread F η i j/8)).le
  rw [adjusted,abs_le]
  constructor <;> linarith only [h1,h2,hk,abs_le.mp (le_refl |R i j|)]

end Interpolate

end Kondo
