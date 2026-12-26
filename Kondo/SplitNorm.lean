module

public import Kondo.BDiag

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Resp

variable {I V : Type} [Fintype I] [Fintype V] {a b k : ℝ}

def keep (P : V → Prop) (x : V → ℂ) := fun i => if P i then x i else 0

theorem keep_sq (P : V → Prop) (x : V → ℂ) :
    len (keep P x)^2 + len (keep (fun i => ¬ P i) x)^2 = len x ^ 2 := by
  rw [len_sq,len_sq,len_sq,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases h : P i <;> simp [keep,h]

theorem Bound.split {M L R : Matrix I V ℂ} (P : V → Prop)
    (h : Bound L a) (g : Bound R b) (hk : 0 ≤ k) (ht : a^2+b^2 ≤ k^2)
    (hl : ∀ i, P i → M.col i = L.col i) (hr : ∀ i, ¬ P i → M.col i = R.col i) :
    Bound M k := by
  refine ⟨hk,fun x => ?_⟩
  let y := keep P x
  let z := keep (fun i => ¬ P i) x
  have he : M *ᵥ x = L *ᵥ y + R *ᵥ z := by
    funext t
    simp only [Matrix.mulVec,dotProduct,Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : P i
    · have hh : M t i = L t i := congrFun (hl i hi) t
      simp [y,z,keep,hi,hh]
    have hh : M t i = R t i := congrFun (hr i hi) t
    simp [y,z,keep,hi,hh]
  rw [he]
  apply ((len_add _ _).trans (add_le_add (h.2 _) (g.2 _))).trans
  apply le_of_sq_le_sq _ (mul_nonneg hk (len_pos _))
  rw [mul_pow,← keep_sq P x]
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  change (a * len y + b * len z)^2 ≤ (a^2+b^2) * (len y^2 + len z^2)
  linarith [sq_nonneg (a * len z - b * len y)]

end Resp

end Kondo
