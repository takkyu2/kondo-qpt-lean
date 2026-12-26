module

public import Kondo.Equal
public import Kondo.ColGram
public import Kondo.PathLaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {s : ℝ}

namespace Levels

variable (L : Levels A)

theorem minimal (ω : Op V →ₗ[ℝ] ℝ) (hw : State ω) : L.equilibrium 0 A ≤ ω A := by
  rw [avg_energy]
  let v (i x : Config V) := L.U x i
  apply hw.basis_lower (e := L.e) (v := v) _ _ _ L.bottom_le
  · intro i
    funext x
    change (A * L.U) x i = L.e i * L.U x i
    rw [L.eigen,Matrix.mul_diagonal,mul_comm]
  · intro i j
    change (L.Uᵀ * L.U) i j = _
    rw [L.left,Matrix.one_apply]
  ext x y
  rw [Matrix.sum_apply]
  change (L.U * L.Uᵀ) x y = _
  rw [L.right]

theorem at_zero {η : V → ℝ} (h : FiniteLaw A η)
    {ω : Op V →ₗ[ℝ] ℝ} (hw : Ground A ω) : L.equilibrium 0 = ω := by
  have hh := (h.2 ω hw).1 _ (L.state 0)
  exact hh.2 (le_antisymm (L.minimal _ hw.1.1) hh.1)

theorem density_mixed (T : ℝ) (o : V → ℕ) (j : V) :
    let Y := fun t => L.cols (L.eqm T) (localLine o j t)
    let X := fun t => L.cols (L.eqm T) (electrons o t)
    (Y false)ᴴ * L.F T * X false - (Y true)ᴴ * L.F T * X true =
      Matrix.of (fun k l => (L.equilibrium T
        (atSite j locZ * ((c o k false)ᵀ * c o l false - (c o k true)ᵀ * c o l true)) : ℂ)) := by
  dsimp only
  ext k l
  rw [Matrix.sub_apply,L.cols_F,L.cols_F,Matrix.of_apply,mul_sub,map_sub,Complex.ofReal_sub]
  simp only [localLine,electrons,transpose_mul,lift_transpose,z_trans,← z_ct,mul_assoc]

theorem equal_spin (T : ℝ) (o : V → ℕ) (i j : V) :
    let Y := fun t => L.cols (L.eqm T) (localLine o j t)
    let X := fun t => L.cols (L.eqm T) (electrons o t)
    ((Y false)ᴴ * L.F T * X false - (Y true)ᴴ * L.F T * X true) i i =
      2 * (L.equilibrium T (atSite j locZ * atSite i elZ) : ℂ) := by
  have he (t : Bool) : (c o i t)ᵀ * c o i t = atSite i ((lower t)ᵀ * lower t) := by
    rw [c_trans,c,left_string]
  have hm := L.density_mixed T o j
  dsimp only at hm ⊢
  rw [hm,Matrix.of_apply,he,he,← lift_sub,elZ,lift_smul,mul_smul_comm,map_smul,smul_eq_mul]
  push_cast
  ring

theorem grand_R (T : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hs : 0 < s) (h : Eom A o J g u) (ht : total V plus * A = A * total V plus)
    (j : V) (t : Bool) :
    let C := fun X : V → Op V => L.cols (L.eqm T) X
    (C (localLine o j t))ᴴ * L.R s * C (electrons o t) =
      freeR J s * ((C (localLine o j t))ᴴ * C (sources o g u t)) * freeR J s +
      freeR J s * (C (spinSource A o g u j t))ᴴ *
        L.R s * C (sources o g u t) * freeR J s :=
  L.line_R _ ho hj hs h j t (L.mean_z _ ht j)

end Levels

end Kondo
