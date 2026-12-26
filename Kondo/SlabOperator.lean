module

public import Kondo.S3Pair

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

open scoped Matrix.Norms.Operator

/-- The two half-interval averages use the same Hamiltonian as the state. -/
def shortSpin (A : Op V) (o : V → ℕ) (g u a : ℝ) (i : V) :=
  (((8:ℕ):ℝ)/(a*g)) • (Slab.slab A o (((2:ℕ):ℝ)*a) i - Slab.slab A o a i +
    (a*u/((4:ℕ):ℝ)) • Slab.slab A o a i)

theorem shortSpin_eq {r : ℝ} (L : Levels A) (h : LocalCost o A r)
    (ho : Function.Injective o) (ha : 0 < a) (hr : 4*a*r ≤ 1)
    (g u : ℝ) (i : V) : shortSpin A o g u a i = Slab.recovery A o g u a i := by
  simp only [shortSpin,Nat.cast_ofNat,Slab.slab_eq L h ho ha.le (by linarith : a*r < 1),
    Slab.slab_eq L h ho (by positivity : 0 ≤ 2*a) (by linarith : 2*a*r < 1),Slab.recovery]

theorem slab_recovery (o : V → ℕ) (J : V → V → ℝ) (g u a z r : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0)
    (hz : 0 ≤ z) (hw : ∀ i, ∑ j, |J i j| ≤ z)
    (hg : 0 < g) (hu : 0 ≤ u) (hb : 2*z+(3*g/4+u/2) ≤ r)
    (ha : 0 < a) (hr : 4*a*r ≤ 1) (i : V) :
    (Slab.slab (H o J g u) o a i)ᵀ = Slab.slab (H o J g u) o a i ∧
    Cap (Slab.slab (H o J g u) o a i - atSite i elZ) (a*r/(1-a*r)) ∧
    Cap (shortSpin (H o J g u) o g u a i - atSite i locZ) (a*(80*r^2+4*u*r)/g) := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u hj)
  have h := Slab.bare ho hj hd hz hw hg.le hu hb
  have he : a*r < 1 := by linarith
  rw [shortSpin_eq L h ho ha hr,Slab.slab_eq L h ho ha.le he]
  exact ⟨Slab.insertion_tr h ho ha.le he i,Slab.first_tail h ho ha.le he i,
    Slab.recover_cap h ho hj hg hu ha hr i⟩

end Kondo
