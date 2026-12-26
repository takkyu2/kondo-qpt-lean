module

public import Kondo.WalkSignal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Diffusion

open Real Trinomial

variable {V : Type} [Fintype V] [DecidableEq V] {J K : V → V → ℝ} {η f v w : V → ℝ}
  {T B P X Y : Matrix V V ℝ} {o : V → ℕ} {ω : Op V →ₗ[ℝ] ℝ}
  {a g C D ε k e r s t c : ℝ} {n m L : ℕ} {i j : V}

def normal (K : V → V → ℝ) (c : ℝ) := c⁻¹ • Matrix.of K

def value (K : V → V → ℝ) := (∑ i, ∑ j, K i j)/Fintype.card V

structure Regular (K : V → V → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  nn : ∀ i j, 0 ≤ K i j
  sym : ∀ i j, K i j = K j i
  row : ∀ i, ∑ j, K i j = c

omit [DecidableEq V] in
theorem Regular.trans (h : Regular K c) : (normal K c)ᵀ = normal K c := by
  ext i j
  simp [normal,h.sym j i]

theorem Regular.prob (h : Regular K c) : normal K c ∈ doublyStochastic ℝ V := by
  apply symmetric_prob h.trans
  · exact fun i j => mul_nonneg (inv_nonneg.mpr h.pos.le) (h.nn i j)
  intro i
  simp only [normal,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,← Finset.mul_sum,h.row,
    inv_mul_cancel₀ h.pos.ne']

theorem Regular.diagonal (h : Regular K c)
    (hr : ∀ i, Readout.degree K i = D) (i : V) : K i i = c-D := by
  have hh (j : V) : K i j = Readout.links K i j + if j = i then K i i else 0 := by
    by_cases he : j = i
    · simp [Readout.links,he]
    simp [Readout.links,he,Ne.symm he]
  have hs := sum_congr (s₁ := univ) rfl fun j _ => hh j
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),h.row] at hs
  change c = Readout.degree K i + _ at hs
  rw [hr] at hs
  linarith

omit [DecidableEq V] in
theorem positive [Nonempty V] (hk : ∀ i j, 0 ≤ K i j)
    (hc : ∀ i, ∑ j, K i j = c) (hd : 0 < Infra.count K) : 0 < c := by
  have hl : offMass K ≤ ∑ i, ∑ j, K j i := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · exact hk _ _
    exact le_rfl
  rw [sum_comm] at hl
  simp only [hc,sum_const,card_univ,nsmul_eq_mul] at hl
  unfold Infra.count at hd
  rw [lt_div_iff₀ (by positivity),zero_mul] at hd
  exact pos_of_mul_pos_right (hd.trans_le hl) (by positivity)

end Diffusion

end Kondo
