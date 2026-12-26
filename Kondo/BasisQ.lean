module

public import Kondo.Boltz

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V] {A B : Op V} {η : V → ℝ} {T : ℝ}

namespace Levels

variable (L : Levels A)

theorem sample_one (i : Config V) : L.U.col i ⬝ᵥ L.U.col i = 1 := by
  change (L.Uᵀ * L.U) i i = _
  rw [L.left,Matrix.one_apply_eq]

theorem sample (i : Config V) (X : Op V) :
    L.rep X i i = expect (L.U.col i) X := by
  rw [expect_apply,L.sample_one,div_one,rep_eq,Matrix.mul_assoc]
  rfl

theorem sample_state (i : Config V) : State (expect (L.U.col i)) :=
  expect_state (unit_nonzero (L.sample_one i))

theorem sample_min {η : V → ℝ} (h : FiniteLaw A η) {i : Config V}
    (hi : L.e i = L.bottom) : Half (expect (L.U.col i)) := by
  obtain ⟨ω,hw⟩ := ground_exists A
  have he : expect (L.U.col i) A = ω A := by
    rw [← L.sample,L.rep_self,diagonal_apply_eq,hi,← L.avg_energy,L.at_zero h hw]
  rw [((h.2 ω hw).1 _ (L.sample_state i)).2 he]
  exact hw.1

theorem select_nonneg (c : Bool) (i : Config V) : 0 ≤ L.rep (selectQ V c) i i := by
  rw [sample]
  have h := (L.sample_state i).2.2 (selectQ V c)
  rwa [select_t,select_sq] at h

theorem select_le (c : Bool) (i : Config V) : L.rep (selectQ V c) i i ≤ 1 := by
  rw [sample]
  have h := (L.sample_state i).2.2 (1 - selectQ V c)
  rw [transpose_sub,transpose_one,select_t,sub_mul,mul_sub (selectQ _ _),mul_one,
    one_mul,select_sq,sub_self,sub_zero,map_sub,(L.sample_state i).1] at h
  exact sub_nonneg.mp h

theorem select_bottom {η : V → ℝ} (h : FiniteLaw A η) (c : Bool) {i : Config V}
    (hi : L.e i = L.bottom) : L.rep (selectQ V c) i i = 1 := by
  rw [sample,half_select (L.sample_min h hi)]

theorem part_eq (T : ℝ) (c : Bool) :
    partitionQ A T c = ∑ i, Real.exp (-L.e i/T) * L.rep (selectQ V c) i i :=
  L.heat_trace _ _

theorem part_min {η : V → ℝ} (h : FiniteLaw A η) (T : ℝ) (c : Bool) :
    Real.exp (-L.bottom/T) ≤ partitionQ A T c := by
  obtain ⟨i,hi⟩ := L.at_bottom
  rw [L.part_eq]
  refine le_trans ?_ (single_le_sum
    (f := fun j => Real.exp (-L.e j/T) * L.rep (selectQ V c) j j)
    (fun j _ => mul_nonneg (Real.exp_pos _).le (L.select_nonneg c j)) (mem_univ i))
  rw [hi,L.select_bottom h c hi,mul_one]

end Levels

end Kondo
