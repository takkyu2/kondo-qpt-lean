module

public import Kondo.BaseVac
public import Kondo.Sector

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Real eigenvectors in the unbundled occupation coordinates used by the states. -/
theorem real_spectrum (A : Matrix ι ι ℝ) (ha : Aᵀ = A) :
    ∃ (e : ι → ℝ) (v : ι → ι → ℝ),
    (∀ i, A *ᵥ v i = e i • v i) ∧
    (∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) ∧
    (∑ i, vecMulVec (v i) (v i)) = 1 := by
  have h : A.IsHermitian := isHermitian_iff_isSymm.mpr ha
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary.val
  have h1 : Uᵀ * U = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact h.eigenvectorUnitary.property.1
  have h2 : U * Uᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact h.eigenvectorUnitary.property.2
  have he : A * U = U * diagonal h.eigenvalues := by
    have hd := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at hd
    change A = U * diagonal h.eigenvalues * Uᵀ at hd
    calc
      A * U = (U * diagonal h.eigenvalues * Uᵀ) * U := congrArg (· * U) hd
      _ = _ := by rw [mul_assoc, h1, mul_one]
  refine ⟨h.eigenvalues, fun i x => U x i, ?_, ?_, ?_⟩
  · intro i
    funext x
    change (A * U) x i = h.eigenvalues i * U x i
    rw [he, Matrix.mul_diagonal, mul_comm]
  · intro i j
    change (Uᵀ * U) i j = _
    rw [h1, Matrix.one_apply]
  · ext x y
    rw [Matrix.sum_apply]
    change (U * Uᵀ) x y = _
    rw [h2]

omit [DecidableEq ι] in
theorem unit_nonzero {v : ι → ℝ} (h : v ⬝ᵥ v = 1) : v ≠ 0 := by
  rintro rfl
  simp at h

omit [DecidableEq ι] in
theorem self_square {v : ι → ℝ} (h : v ⬝ᵥ v = 1) :
    vecMulVec v v * vecMulVec v v = vecMulVec v v := by
  rw [vecMulVec_mul_vecMulVec, h, one_smul]

variable {V : Type} [Fintype V] {ω : Op V →ₗ[ℝ] ℝ}

theorem State.rank (h : State ω) (v : Config V → ℝ) (hv : v ⬝ᵥ v = 1) :
    0 ≤ ω (vecMulVec v v) := by
  have he := h.2.2 (vecMulVec v v)
  rwa [transpose_vecMulVec, self_square hv] at he

theorem rank_eigen {A : Op V} {v : Config V → ℝ} {e : ℝ} (he : A *ᵥ v = e • v) :
    A * vecMulVec v v = e • vecMulVec v v := by
  rw [Matrix.mul_vecMulVec, he]
  ext x y
  simp

theorem State.basis_lower (h : State ω) {A : Op V} {l : ℝ}
    {e : Config V → ℝ} {v : Config V → Config V → ℝ}
    (he : ∀ i, A *ᵥ v i = e i • v i)
    (hv : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0)
    (hs : (∑ i, vecMulVec (v i) (v i)) = 1)
    (hl : ∀ i, l ≤ e i) : l ≤ ω A := by
  have hx (i : Config V) : l * ω (vecMulVec (v i) (v i)) ≤ ω (A * vecMulVec (v i) (v i)) := by
    have hh : v i ⬝ᵥ v i = 1 := by simp [hv]
    rw [rank_eigen (he i), map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hl i) (h.rank _ hh)
  have hb := sum_le_sum (s := univ) fun i _ => hx i
  rwa [← Finset.mul_sum, ← map_sum, ← map_sum, ← Finset.mul_sum, hs,
    mul_one, h.1, mul_one] at hb

theorem State.spectral_lower (h : State ω) (A : Op V)
    (ha : Aᵀ = A) (l : ℝ)
    (hl : ∀ e : ℝ, ∀ v : Config V → ℝ, v ⬝ᵥ v = 1 → A *ᵥ v = e • v → l ≤ e) :
    l ≤ ω A := by
  obtain ⟨e, v, he, hv, hs⟩ := real_spectrum A ha
  exact h.basis_lower he hv hs fun i => hl _ _ (by simp [hv]) (he i)

theorem min_eigen (A : Op V) (ha : Aᵀ = A) :
    ∃ (e : ℝ) (v : Config V → ℝ), v ⬝ᵥ v = 1 ∧ A *ᵥ v = e • v ∧
      ∀ ρ : Op V →ₗ[ℝ] ℝ, State ρ → e ≤ ρ A := by
  obtain ⟨e, v, he, hv, hs⟩ := real_spectrum A ha
  obtain ⟨i, _, hi⟩ := exists_min_image univ e univ_nonempty
  exact ⟨e i, v i, by simp [hv], he i, fun ρ h => h.basis_lower he hv hs fun j => hi j (mem_univ _)⟩

theorem kinetic_trans (o : V → ℕ) (J : V → V → ℝ) (hs : ∀ i j, J i j = J j i) :
    (kinetic o J)ᵀ = kinetic o J := by
  simp only [kinetic, transpose_neg, transpose_sum, transpose_smul,
    transpose_mul, transpose_transpose]
  rw [neg_inj, sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]

theorem H_trans (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (hs : ∀ i j, J i j = J j i) :
    (H o J g u)ᵀ = H o J g u := by
  simp [H_shift, atomic, kinetic_trans o J hs, transpose_sum]

end Kondo
