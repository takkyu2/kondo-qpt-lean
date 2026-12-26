module

public import Kondo.WickHull

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {D Y : Type} [Fintype D] {w : D → ℝ} {a : ℝ}

/-- Separation of a finite, weighted absolutely convex hull of functions.
The tests need no bound on the number of suffix variables. -/
theorem dual_source (hw : ∀ i, 0 < w i) (ha : 0 < a)
    (B : D → Y → ℝ) (R : Y → ℝ)
    (h : ∀ L : (Y → ℝ) →L[ℝ] ℝ, (∀ i, |L (B i)| ≤ w i) → |L R| ≤ a) :
    ∃ c : D → ℝ, (∑ i, |c i| * w i) ≤ a ∧ ∑ i, c i • B i = R := by
  let p := Fintype.linearCombination ℝ B
  let s := p '' budget w a
  suffices R ∈ s by
    obtain ⟨c,hc,hr⟩ := this
    exact ⟨c,hc,hr⟩
  have hx : Convex ℝ s := (budget_convex fun i => (hw i).le).linear_image p
  have hc : IsCompact s := (budget_compact hw).image p.continuous_of_finiteDimensional
  by_contra hn
  obtain ⟨L,r,hl,hr⟩ := geometric_hahn_banach_closed_point hx hc.isClosed hn
  have rp : 0 < r := by
    have hz : (0 : D → ℝ) ∈ budget w a := by simp [budget,ha.le]
    simpa using hl _ (Set.mem_image_of_mem p hz)
  have hb (i : D) (e : ℝ) (he : |e| = 1) : (a/r) * (e * L (B i)) ≤ w i := by
    have hp := hl _ (Set.mem_image_of_mem p (budget_point hw ha.le i e he))
    have heq : p (Pi.single i (e*(a/w i))) = (e*(a/w i)) • B i := by
      change (∑ j, (Pi.single i (e*(a/w i)) : D → ℝ) j • B j) = _
      simp [Pi.single_apply,ite_smul]
    rw [heq,map_smul,smul_eq_mul] at hp
    have hw' := hw i
    field_simp at hp ⊢
    linarith
  have hm := h ((a/r) • L) (fun i => by
    rw [smul_apply,smul_eq_mul,abs_le]
    constructor <;> linarith only [hb i 1 (by norm_num),hb i (-1) (by norm_num)])
  rw [smul_apply,smul_eq_mul,abs_of_pos (mul_pos (div_pos ha rp)
    (rp.trans hr)),div_mul_eq_mul_div,div_le_iff₀ rp] at hm
  exact (mul_lt_mul_of_pos_left hr ha).not_ge hm

end Wick

end Kondo
