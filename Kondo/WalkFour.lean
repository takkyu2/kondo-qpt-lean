module

public import Kondo.HarmonicRow
public import Kondo.WaveBasis

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Set
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Conduct

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {s z d b : ℝ}
  {f : V → D → V} {A B : Matrix V V ℂ}

abbrev Six := Axis × Bool

theorem second (hj : ∀ i j, J i j = J j i) (x : V) :
    square (hopping J) x = ∑ j, (J x j)^2 := by
  exact sum_congr rfl fun j _ => by
    rw [hopping,of_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs,hj j x]

theorem fourth (hj : ∀ i j, J i j = J j i) (x : V)
    (g : Six → V) (hg : Function.Injective g) (hn : ∀ d, g d ≠ x)
    (ha : ∀ u : V → ℂ, (hopping J *ᵥ (hopping J *ᵥ u)) x = z*u x + ∑ d, u (g d)) :
    square (hopping J * hopping J) x = z^2+6 := by
  let A := hopping J * hopping J
  have he : Aᴴ = A := by simp only [A,conjTranspose_mul,hopping_adj hj]
  have hu (y : V) : A x y = (z:ℂ)*(if x = y then 1 else 0) +
      ∑ d, if g d = y then (1:ℂ) else 0 := by
    have ht := ha (Pi.single y 1)
    rw [mulVec_mulVec] at ht
    simpa [A,mulVec,dotProduct,Pi.single_apply] using ht
  have h0 : A x x = z := by simp [hu,hn]
  have h1 (d : Six) : A x (g d) = 1 := by simp [hu,Ne.symm (hn d),hg.eq_iff]
  have h2 (y : V) : A y x = conj (A x y) :=
    (congrArg (fun T : Matrix V V ℂ => T y x) he.symm).trans (by simp)
  have hh := ha (fun y => A y x)
  rw [mulVec_mulVec] at hh
  change (A * A) x x = (z:ℂ)*A x x + ∑ d, A (g d) x at hh
  have hv : (A * A) x x = (↑(square A x) : ℂ) :=
    (congrArg (fun T : Matrix V V ℂ => (T*A) x x) he.symm).trans (gram_entry _ x)
  rw [hv,h0] at hh
  have hg' (d : Six) : A (g d) x = 1 := by rw [h2,h1,map_one]
  simp only [hg',sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul] at hh
  have ht : (↑(square A x) : ℂ) = ((z^2+6:ℝ) : ℂ) := by
    rw [hh]
    push_cast
    ring
  exact Complex.ofReal_injective ht

end Conduct

end Kondo
