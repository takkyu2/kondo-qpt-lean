module

public import Kondo.PSDInt

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {J : V → V → ℝ}
  {l r : W → V} {η : W → ℝ} {s d : ℝ}

theorem double_int {A : ℝ → Matrix W W ℝ} (hd : 0 < d)
    (hp : ∀ t > d, (A t).PosSemidef)
    (hi : ∀ i j, IntegrableOn (fun t => A t i j) (Set.Ioi d)) :
    (Matrix.of fun i j => (2*(∫ t in Set.Ioi d, A t i j) -
      ∫ t in Set.Ioi (2*d), A t i j)/(2*Real.pi)).PosSemidef := by
  have h1 := integral (A := A) measurableSet_Ioi hp hi
  have hd' : d ≤ 2*d := by linarith
  have he (i j : W) := (hi i j).mono_set (Set.Ioc_subset_Ioi_self (a := 2*d))
  have h2 := integral (A := A) measurableSet_Ioc (fun t ht => hp t ht.1) he
  convert (h1.add h2).smul (inv_nonneg.mpr (show 0 ≤ 2*Real.pi by positivity)) using 1
  ext i j
  have ho : Disjoint (Set.Ioc d (2*d)) (Set.Ioi (2*d)) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₁.2) h₂
  have hs := setIntegral_union ho measurableSet_Ioi (he i j)
    ((hi i j).mono_set (Set.Ioi_subset_Ioi hd'))
  rw [Set.Ioc_union_Ioi_eq_Ioi hd'] at hs
  simp only [Matrix.smul_apply, Matrix.add_apply,of_apply,smul_eq_mul,hs]
  ring

end Mirror

theorem mirror_kernel {V : Type} [Fintype V] {W : Type} [Fintype W] (J : V → V → ℝ)
    (l r : W → V) (η : W → ℝ) (d : ℝ) (hd : 0 < d)
    (h : Function.Bijective (Sum.elim l r))
    (hj : ∀ i j, J i j = J j i)
    (he : ∀ i j, J (l i) (l j)*η j = -η i * J (r i) (r j))
    (hm : ∀ i j, i ≠ j → J (l i) (r j) = 0)
    (hc : ∀ i, 0 ≤ η i * J (l i) (r i)) (hsign : ∀ i, η i * η i = 1) :
    (Matrix.of fun i j => freeK J d (l i) (r j)).PosSemidef := by
  have hk := Mirror.double_int (W := W) (A := fun s => Matrix.of fun i j => ‖freeR J s (l i) (r j)‖^2)
    hd (fun _ hs => Mirror.bubble h hj he hm hc hsign (hd.trans hs))
    (fun i j => tail_integrable hj hd (l i) (r j))
  simpa only [freeK,freeTail,Nat.cast_ofNat,Matrix.of_apply] using hk

end Kondo
