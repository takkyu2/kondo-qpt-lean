module

public import Kondo.Vacuum

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V]

abbrev Entries (V : Type) := Config V → Config V → ℝ

def coords (ω : Op V →ₗ[ℝ] ℝ) : Entries V := fun x y => ω (Matrix.single x y 1)

def density (w : Entries V) : Op V →ₗ[ℝ] ℝ where
  toFun A := ∑ x, ∑ y, A x y * w x y
  map_add' A B := by simp [add_mul, sum_add_distrib]
  map_smul' a A := by simp [mul_assoc, Finset.mul_sum]

theorem density_coords (ω : Op V →ₗ[ℝ] ℝ) : density (coords ω) = ω := by
  apply LinearMap.ext
  intro A
  change (∑ x, ∑ y, A x y * ω (Matrix.single x y 1)) = ω A
  have h (x y : Config V) : A x y * ω (Matrix.single x y 1) = ω (Matrix.single x y (A x y)) := by
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [h, ← map_sum, ← Matrix.matrix_eq_sum_single]

theorem continuous_density (A : Op V) : Continuous (fun w : Entries V => density w A) := by
  change Continuous (fun w : Entries V => ∑ x, ∑ y, A x y * w x y)
  fun_prop

theorem half_closed (V : Type) [Fintype V] :
    IsClosed {w : Entries V | Half (density w)} := by
  unfold Half State
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (IsClosed.inter (isClosed_eq (continuous_density _) continuous_const)
      (IsClosed.inter (isClosed_iInter fun A => isClosed_eq (continuous_density Aᵀ)
        (continuous_density A)) (isClosed_iInter fun A =>
          isClosed_le continuous_const (continuous_density (Aᵀ * A))))) ?_
  exact isClosed_eq (continuous_density _) continuous_const

variable {ω : Op V →ₗ[ℝ] ℝ}

theorem State.diag_nonneg (h : State ω) (x : Config V) : 0 ≤ coords ω x x := by
  simpa [coords] using h.2.2 (Matrix.single x x 1)

theorem State.diag_le (h : State ω) (x : Config V) : coords ω x x ≤ 1 := by
  have c : (∑ y, coords ω y y) = 1 := by simp [coords, ← map_sum, sum_single_one, h.1]
  exact (single_le_sum (f := fun y => coords ω y y) (fun y _ => h.diag_nonneg y)
    (mem_univ x)).trans c.le

theorem State.coords_bound (h : State ω) (x y : Config V) : |coords ω x y| ≤ 1 := by
  have c : coords ω x y ^ 2 ≤ coords ω x x * coords ω y y := by
    simpa [coords] using h.cs (Matrix.single x x 1) (Matrix.single x y 1)
  have hc := c.trans (mul_le_mul (h.diag_le x) (h.diag_le y) (h.diag_nonneg y) zero_le_one)
  rw [abs_le]
  constructor <;> nlinarith

def entryBox (V : Type) : Set (Entries V) := Set.Icc (fun _ _ => -1) (fun _ _ => 1)

theorem State.coords_mem (h : State ω) : coords ω ∈ entryBox V :=
  ⟨fun x y => (abs_le.mp (h.coords_bound x y)).1,
   fun x y => (abs_le.mp (h.coords_bound x y)).2⟩

/-- Existence for every finite real Hamiltonian with the exact canonical constraint. -/
theorem ground_exists (A : Op V) : ∃ ω, Ground A ω := by
  let S := entryBox V ∩ {w : Entries V | Half (density w)}
  have hc : IsCompact S := isCompact_Icc.inter_right (half_closed V)
  have hn : S.Nonempty :=
    ⟨coords (expect (vacuum V)), (vac_half V).1.coords_mem, by
      change Half (density (coords _)); rw [density_coords]; exact vac_half V⟩
  obtain ⟨w, hw, hm⟩ := hc.exists_isMinOn hn (continuous_density A).continuousOn
  refine ⟨density w, hw.2, ?_⟩
  intro ρ hρ
  have hmem : coords ρ ∈ S := ⟨hρ.1.coords_mem, by
    change Half (density (coords _)); rw [density_coords]; exact hρ⟩
  have hx : density w A ≤ density (coords ρ) A := hm hmem
  rwa [density_coords] at hx

end Kondo
