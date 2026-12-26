module

public import Kondo.Block

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V]

def modes (I : Pattern V) (a : Tag) : Finset V := univ.filter fun i => I i = a
def qCount (I : Pattern V) : ℕ := (modes I 2).card
def tCount (I : Pattern V) : ℕ := (modes I 1).card
def cost (I : Pattern V) : ℝ := tCount I + 3/4 * (qCount I : ℝ)
def level (I : Pattern V) (g u : ℝ) : ℝ := g * cost I + u/2 * qCount I

@[simp] theorem mem_modes (I : Pattern V) (a : Tag) (i : V) :
    i ∈ modes I a ↔ I i = a := by simp [modes]

@[simp] theorem tCount_zero : tCount (0 : Pattern V) = 0 := by simp [tCount, modes]
@[simp] theorem qCount_zero : qCount (0 : Pattern V) = 0 := by simp [qCount, modes]
@[simp] theorem cost_zero : cost (0 : Pattern V) = 0 := by simp [cost]
@[simp] theorem level_zero (g u : ℝ) : level (0 : Pattern V) g u = 0 := by simp [level]

theorem count_pos {I : Pattern V} (h : I ≠ 0) : 1 ≤ tCount I + qCount I := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  change I i ≠ 0 at hi
  have h12 : I i = 1 ∨ I i = 2 := by revert hi; generalize I i = a; decide +revert
  rcases h12 with ha | ha
  · have hp : 0 < tCount I := Finset.card_pos.mpr ⟨i,(mem_modes _ _ _).mpr ha⟩
    omega
  · have hp : 0 < qCount I := Finset.card_pos.mpr ⟨i,(mem_modes _ _ _).mpr ha⟩
    omega

theorem cost_pos {I : Pattern V} (h : I ≠ 0) : 3/4 ≤ cost I := by
  have he : (1:ℝ) ≤ (tCount I:ℝ) + qCount I := by exact_mod_cast count_pos h
  unfold cost
  linarith [Nat.cast_nonneg (α := ℝ) (tCount I)]

theorem total_part (I : Pattern V) (a : Tag) :
    (∑ i : V, partAt i a) * block I = ((modes I a).card : ℝ) • block I := by
  simp only [Finset.sum_mul, partAt_block, ← Finset.sum_filter, sum_const, modes,
    Nat.cast_smul_eq_nsmul]

theorem full_T (I : Pattern V) :
    (∑ i : V, T i) * block I = (tCount I : ℝ) • block I := by
  simpa only [partAt_one, tCount] using total_part I 1

theorem full_Q (I : Pattern V) :
    (∑ i : V, Q i) * block I = (qCount I : ℝ) • block I := total_part I 2

def atomic (V : Type) [Fintype V] (g u : ℝ) : Op V :=
  g • (∑ i : V, T i) + (3*g/4+u/2) • (∑ i : V, Q i)

theorem H_shift (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) :
    H o J g u = kinetic o J + atomic V g u - (Fintype.card V * (3*g/4)) • 1 := by
  simp only [H, onsite, atomic, Finset.sum_add_distrib, ← Finset.smul_sum,
    sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
  module

theorem atomic_block (I : Pattern V) (g u : ℝ) :
    atomic V g u * block I = level I g u • block I := by
  rw [atomic, add_mul, smul_mul_assoc, smul_mul_assoc, full_T, full_Q, level, cost]
  module

theorem charge_off (I : Pattern V) {i : V} (h : I i ≠ 2) :
    atSite i charge * block I = 0 := by
  rw [block, local_tensor]
  apply tensorOp_zero (i := i)
  simp [charge_part,h]

theorem totalQ_modes (I : Pattern V) :
    totalQ V * block I = ∑ i ∈ modes I 2, atSite i charge * block I := by
  rw [totalQ, Finset.sum_mul]
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  exact charge_off I (by simpa using hi)

theorem totalQ_single {I : Pattern V} (h : qCount I = 1) :
    (totalQ V * totalQ V) * block I = block I := by
  obtain ⟨i, he⟩ := Finset.card_eq_one.mp h
  have hi := (mem_modes I 2 i).mp (by simp [he])
  have ht : totalQ V * block I = atSite i charge * block I := by
    simp only [totalQ_modes, he, sum_singleton]
  rw [mul_assoc, ht, charge_block, ← mul_assoc, ht, charge_block,
    mul_assoc, ← lift_mul, ← Q, ← partAt_two, block_partAt I i 2]
  simp [hi]

@[simp] theorem totalQ_trans (V : Type) [Fintype V] : (totalQ V)ᵀ = totalQ V := by
  simp [totalQ, transpose_sum]

theorem block_cap {ω : Op V →ₗ[ℝ] ℝ} (h : State ω) (I : Pattern V) :
    ω ((totalQ V * totalQ V) * block I) ≤ (qCount I : ℝ)^2 * ω (block I) := by
  have he := h.sum_sq (fun i : ↥(modes I 2) => atSite i.val charge * block I)
  have hj (i : ↥(modes I 2)) : (atSite i.val charge * block I)ᵀ *
      (atSite i.val charge * block I) = block I := by
    have hi := (mem_modes _ _ _).mp i.property
    rw [transpose_mul, block_trans, lift_transpose, charge_trans, mul_assoc,
      ← mul_assoc (atSite _ _), ← lift_mul]
    change block I * (Q _ * block I) = _
    simp [hi]
  simp_rw [hj] at he
  have hh : (∑ i : ↥(modes I 2), atSite i.val charge * block I) =
      ∑ i ∈ modes I 2, atSite i charge * block I :=
    Finset.sum_attach (modes I 2) (fun i => atSite i charge * block I)
  rw [hh] at he
  rw [← totalQ_modes, transpose_mul, block_trans, totalQ_trans, ← totalQ_block,
    mul_assoc, ← mul_assoc (block I), ← totalQ_block I, mul_assoc (totalQ V), block_sq] at he
  simpa only [qCount, sq, mul_assoc, Finset.sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] using he

end Kondo
