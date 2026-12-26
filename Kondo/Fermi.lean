module

public import Kondo.Transitions

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

/-- Fermi factor at a transition frequency. The value at a repeated
energy at temperature zero is fixed by the normalized ground projection. -/
def fermi (T x : ℝ) :=
  if T = 0 then (if x < 0 then 1 else if x = 0 then 1/((2:ℕ):ℝ) else 0)
  else (1 + Real.exp (x/T))⁻¹

namespace Levels

variable (L : Levels A) [Nonempty I]

def bottom := univ.inf' univ_nonempty L.e

theorem bottom_le (i : I) : L.bottom ≤ L.e i := Finset.inf'_le _ (mem_univ i)

theorem at_bottom : ∃ i, L.e i = L.bottom := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ L.e univ_nonempty
  exact ⟨i,le_antisymm (le_inf' _ _ (fun j hj => hi j hj)) (L.bottom_le _)⟩

def raw (T : ℝ) (i : I) :=
  if T = 0 then (if L.e i = L.bottom then (1:ℝ) else 0)
  else Real.exp ((L.bottom - L.e i)/T)

theorem raw_nonneg (T : ℝ) (i : I) : 0 ≤ L.raw T i := by
  unfold raw
  split_ifs <;> positivity

theorem raw_sum (T : ℝ) : 0 < ∑ i, L.raw T i := by
  obtain ⟨i,hi⟩ := L.at_bottom
  exact sum_pos' (fun j _ => L.raw_nonneg T j) ⟨i,mem_univ i,by simp [raw,hi]⟩

def eqm (T : ℝ) : Weights I where
  p i := L.raw T i / ∑ j, L.raw T j
  pos i := div_nonneg (L.raw_nonneg _ _) (L.raw_sum _).le
  mass := by rw [← Finset.sum_div,div_self (L.raw_sum T).ne']

theorem eqm_eq {i j : I} (h : L.e i = L.e j) (T : ℝ) :
    (L.eqm T).p i = (L.eqm T).p j := by
  simp [eqm,raw,h]

theorem empty_weight {i : I} (h : L.bottom < L.e i) : (L.eqm 0).p i = 0 := by
  simp [eqm,raw,h.ne']

theorem grand (T : ℝ) (i j : I) :
    ((L.eqm T).p i + (L.eqm T).p j) * fermi T (L.e j - L.e i) = (L.eqm T).p j := by
  by_cases ht : T = 0
  · subst T
    rcases lt_trichotomy (L.e j) (L.e i) with hl|he|hg
    · rw [L.empty_weight ((L.bottom_le j).trans_lt hl)]
      simp [fermi,sub_neg.mpr hl]
    · rw [L.eqm_eq he,fermi]
      simp only [he,sub_self,lt_self_iff_false,↓reduceIte]
      ring
    rw [L.empty_weight ((L.bottom_le i).trans_lt hg)]
    simp [fermi,not_lt.mpr (sub_pos.mpr hg).le,sub_ne_zero.mpr hg.ne']
  have he : L.raw T j * Real.exp ((L.e j - L.e i)/T) = L.raw T i := by
    simp only [raw,ht,↓reduceIte,← Real.exp_add,← add_div,sub_add_sub_cancel]
  rw [fermi,ite_eq_right ht,← div_eq_mul_inv,div_eq_iff (by positivity : (1:ℝ) +
    Real.exp ((L.e j - L.e i)/T) ≠ 0)]
  simp only [eqm]
  rw [← add_div,div_mul_eq_mul_div,mul_add,mul_one,he,add_comm]

end Levels

end Kondo
