module

public import Kondo.Even

@[expose] public section

noncomputable section

open Classical Matrix Finset
open NormedSpace

namespace Kondo

variable {V : Type} [Fintype V]

def totalC (C : Table V) : Op V := ∑ I, C I

def dressed (C : Table V) (X : Op V) : Op V := dress (totalC C) X

def residual (o : V → ℕ) (X : Op V) := X - create o X

def drive (o : V → ℕ) (g u : ℝ) (X : Op V) : Table V := fun I =>
  if I = 0 then 0 else (-(level I g u)⁻¹) • piece o I X

/-- The Kirkwood-Thomas equation in the full occupation space. -/
def kt (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (C : Table V) :=
  drive o g u (dressed C (kinetic o J))

def offset (V : Type) [Fintype V] (g : ℝ) := (Fintype.card V:ℝ) * (3*g/4)

theorem residual_vac (o : V → ℕ) (X : Op V) :
    residual o X * block 0 = 0 := by
  rw [residual, sub_mul, create_column, sub_self]

variable {o : V → ℕ} {C : Table V} {J : V → V → ℝ} {g u : ℝ}

theorem kt_cluster (ho : Function.Injective o) (h : Cluster o C) :
    Cluster o (kt o J g u C) := by
  have he := dress_even h (gamma_kinetic o J)
  constructor
  · intro I
    unfold kt drive
    split
    · exact Pure.zero _ _
    · exact (piece_pure o ho _ _).smul _
  · intro I hi
    have hh : piece o I (dressed C (kinetic o J)) = 0 := odd_piece ho he hi
    simp [kt,drive,hh]
  · simp [kt,drive]

theorem pure_identity (o : V → ℕ) : Pure o 0 1 := by
  have he : active (0:Pattern V) = ∅ := by ext; simp
  constructor
  · rw [he, emptyAt_nil, one_mul]
  · simp
  · intro i _ p X _
    simp

theorem piece_nil (ho : Function.Injective o) (X : Op V) :
    piece o 0 X = vacEval V X • 1 := by
  apply Pure.unique ho (piece_pure o ho _ _) ((pure_identity o).smul _)
  rw [piece_column, vac_compress, smul_mul_assoc, one_mul]

theorem level_pos (hg : 0 < g) (hu : 0 ≤ u) {I : Pattern V} (hi : I ≠ 0) :
    0 < level I g u := by
  have hh : 0 < cost I := lt_of_lt_of_le (by norm_num) (cost_pos hi)
  unfold level
  positivity

theorem drive_cancel (ho : Function.Injective o) (hg : 0 < g) (hu : 0 ≤ u) (X : Op V) :
    (∑ I, level I g u • drive o g u X I) + create o X = vacEval V X • 1 := by
  rw [← sum_piece o, ← sum_add_distrib, sum_eq_single (0:Pattern V)]
  · simp [piece_nil ho]
  · intro I _ hi
    have he := (level_pos hg hu hi).ne'
    simp only [drive, hi, ↓reduceIte, smul_smul, mul_neg, mul_inv_cancel₀ he, neg_one_smul,
      neg_add_cancel]
  · simp

theorem dress_H (ho : Function.Injective o) (hg : 0 < g) (hu : 0 ≤ u)
    (h : Cluster o C) (hf : kt o J g u C = C) :
    dressed C (H o J g u) =
      (vacEval V (dressed C (kinetic o J)) - offset V g) • (1 : Op V) +
        atomic V g u + residual o (dressed C (kinetic o J)) := by
  have hc := drive_cancel ho hg hu (dressed C (kinetic o J))
  change (∑ I, level I g u • kt o J g u C I) + _ = _ at hc
  rw [hf] at hc
  have hm := Cluster.atomic ho h univ g u
  have hh : dress (totalC C) (atomic V g u) = atomic V g u +
      (vacEval V (dressed C (kinetic o J)) • 1 - create o (dressed C (kinetic o J))) :=
    hm.trans (congrArg (atomic V g u + ·) (eq_sub_of_add_eq hc))
  have ht : dress (totalC C) (H o J g u) =
      dressed C (kinetic o J) + dress (totalC C) (atomic V g u) -
      offset V g • (1 : Op V) := by
    rw [H_shift, sub_eq_add_neg, dress_add, dress_add, ← neg_smul, dress_smul,
      dress_fixed (Commute.one_right (totalC C)), neg_smul, ← sub_eq_add_neg]
    rfl
  rw [dressed, ht, hh, sub_smul, residual]
  abel

theorem kt_eigen (ho : Function.Injective o) (hg : 0 < g) (hu : 0 ≤ u)
    (h : Cluster o C) (hf : kt o J g u C = C) :
    let v := exp (totalC C) *ᵥ vacuum V
    v ≠ 0 ∧ H o J g u *ᵥ v =
      (vacEval V (dressed C (kinetic o J)) - offset V g) • v := by
  have hv : exp (totalC C) *ᵥ vacuum V ≠ 0 := by
    intro hx
    have he := congrArg (fun v => exp (-totalC C) *ᵥ v) hx
    rw [mulVec_mulVec, exp_cancel, one_mulVec, mulVec_zero] at he
    exact vacuum_ne V he
  refine ⟨hv, ?_⟩
  have ha : atomic V g u *ᵥ vacuum V = 0 := by
    rw [← vacuum_fix V, mulVec_mulVec, atomic_block, level_zero, zero_smul, zero_mulVec]
  have hr : residual o (dressed C (kinetic o J)) *ᵥ vacuum V = 0 := by
    rw [← vacuum_fix V, mulVec_mulVec, residual_vac, zero_mulVec]
  have ht := congrArg (fun X : Op V => X *ᵥ vacuum V) (dress_H ho hg hu h hf)
  simp only [add_mulVec, ha, hr, add_zero, smul_mulVec, one_mulVec] at ht
  have he := congrArg (fun v => exp (totalC C) *ᵥ v) ht
  simp only [dressed, dress, mulVec_mulVec, ← mul_assoc, exp_cancel', one_mul, mulVec_smul] at he
  simpa only [mulVec_mulVec,dressed,dress] using he

end Kondo
