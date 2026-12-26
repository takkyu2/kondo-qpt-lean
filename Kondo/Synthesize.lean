module

public import Kondo.Gram

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] (o : V → ℕ) {I : Pattern V} {A B : Op V}

def create (A : Op V) : Op V :=
  ∑ x : Config V, vacEval V ((word o x)ᵀ * A) • word o x

def piece (I : Pattern V) (A : Op V) := create o (block I * A)

theorem create_column (A : Op V) : create o A * block 0 = A * block 0 := by
  have he (x : Config V) : cell x * (A * block 0) =
      (vacEval V ((word o x)ᵀ * A) • word o x) * block 0 := by
    rw [← word_excites o x, mul_assoc (word o x), mul_assoc,
      ← mul_assoc ((block 0:Op V) * _), mul_assoc (block 0), vac_compress,
      mul_smul_comm, smul_mul_assoc]
  rw [create, Finset.sum_mul]
  simp_rw [← he]
  rw [← Finset.sum_mul, cell_sum, one_mul]

theorem piece_column (I : Pattern V) (A : Op V) :
    piece o I A * block 0 = block I * A * block 0 := create_column o _

@[simp] theorem create_zero : create o 0 = 0 := by simp [create]
@[simp] theorem piece_zero (I : Pattern V) : piece o I 0 = 0 := by simp [piece]

theorem create_add (A B : Op V) : create o (A+B) = create o A + create o B := by
  simp only [create, mul_add, map_add, add_smul, sum_add_distrib]

theorem create_smul (a : ℝ) (A : Op V) : create o (a • A) = a • create o A := by
  simp only [create, mul_smul_comm, map_smul, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem create_sum {D : Type} (s : Finset D) (f : D → Op V) :
    create o (∑ i ∈ s, f i) = ∑ i ∈ s, create o (f i) := by
  simp only [create, Finset.mul_sum, map_sum, sum_smul]
  exact sum_comm

theorem sum_piece (A : Op V) : ∑ I, piece o I A = create o A := by
  simp only [piece, ← create_sum, ← Finset.sum_mul, block_sum, one_mul]

theorem piece_pure (ho : Function.Injective o) (I : Pattern V) (A : Op V) :
    Pure o I (piece o I A) := by
  apply Pure.sum
  intro x _
  by_cases he : tags x = I
  · subst I
    exact (word_pure ho x).smul _
  · have hf : block I * (word o x * block 0) = 0 := by rw [tagged_hit o ho]; simp [he]
    have ht := congrArg Matrix.transpose hf
    simp only [transpose_mul, block_trans, transpose_zero] at ht
    rw [← eval_left ((word o x)ᵀ * _), ← mul_assoc, ← mul_assoc, ht, zero_mul, map_zero,
      zero_smul]
    exact Pure.zero _ _

theorem piece_norm (I : Pattern V) (A : Op V) :
    vacNorm (piece o I A) = vacNorm (block I * A) := vnorm_eq (piece_column o I A)

theorem maker_src (i : V) {a : Orb} (h : a ≠ 0) :
    maker o i a * P i = maker o i a := by
  apply mat_source (P_trans i) (P_sq i)
  simp [maker_norm, h]

theorem maker_dst (i : V) {a : Orb} (h : a ≠ 0) : P i * maker o i a = 0 := by
  change place o i false singlet * place o i (bit a) (stepUp a) = _
  rw [place_mul, stepUp, ite_eq_right h, singlet_unit, ite_eq_right h, place_zero]

variable {o}

theorem Pure.exterior (ha : Pure o I A) (he : signPat I = 1) :
    Exterior o ∅ A := by
  intro i _ a
  by_cases hi : I i = 0
  · symm
    simpa [he,maker] using ha.away i hi _ _ (stepUp_graded a)
  by_cases h : a = 0
  · simp [h]
  calc
    _ = maker o i a * P i * A := by rw [maker_src o i h]
    _ = 0 := by rw [mul_assoc, ha.no_return hi, mul_zero]
    _ = A * P i * maker o i a := by rw [mul_assoc, maker_dst o i h, mul_zero]
    _ = _ := by rw [ha.leg hi]

theorem Exterior.create_comm (ha : Exterior o ∅ A) (B : Op V) :
    create o B * A = A * create o B := by
  have he (x : Config V) : word o x * A = A * word o x :=
    wordList_comm o x _ A fun i _ => ha i (notMem_empty _) _
  simp only [create, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, he]

end Kondo
