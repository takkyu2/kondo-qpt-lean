module

public import Kondo.Bulk

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

def honeyMod (L : ℕ) (i : Bool × ℤ × ℤ) : Honey L :=
  (i.1,i.2.1,i.2.2)

def cubeMod (m : ℕ) (i : Axis → ℤ) : Cube m := fun a => i a

theorem eventually_cast {i j : ℤ} (h : i ≠ j) (N : ℕ → ℕ) (hN : ∀ n, n ≤ N n) :
    ∀ᶠ n in atTop, (i : ZMod (N n)) ≠ (j : ZMod (N n)) := by
  filter_upwards [eventually_gt_atTop (i-j).natAbs] with n hn
  intro he
  have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd (i-j) (N n)).mp (by rw [Int.cast_sub, he,sub_self])
  have hd := Int.natAbs_dvd_natAbs.mpr ht
  rw [Int.natAbs_natCast] at hd
  exact (not_lt_of_ge (Nat.le_of_dvd (by omega) hd)) (hn.trans_le (hN n))

theorem honey_separates (i j : Bool × ℤ × ℤ) (h : i ≠ j) :
    ∀ᶠ n in atTop, honeyMod n i ≠ honeyMod n j := by
  by_cases h₀ : i.1 = j.1
  · by_cases h₁ : i.2.1 = j.2.1
    · have h₂ : i.2.2 ≠ j.2.2 := fun he => h (Prod.ext h₀ (Prod.ext h₁ he))
      filter_upwards [eventually_cast h₂ (·+3) (by intro; omega)] with n hn
      exact fun he => hn (congrArg (fun x : Honey n => x.2.2) he)
    filter_upwards [eventually_cast h₁ (·+3) (by intro; omega)] with n hn
    exact fun he => hn (congrArg (fun x : Honey n => x.2.1) he)
  exact Eventually.of_forall fun n he => h₀ (congrArg (fun x : Honey n => x.1) he)

theorem cube_separates (i j : Axis → ℤ) (h : i ≠ j) :
    ∀ᶠ n in atTop, cubeMod n i ≠ cubeMod n j := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  filter_upwards [eventually_cast ha (fun n => 4*n+6) (by intro; omega)] with n hn
  exact fun he => hn (congrFun he a)

end Kondo
