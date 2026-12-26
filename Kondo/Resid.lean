module

public import Kondo.Transitions

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

def poleDen (s x : ℝ) : ℂ := Complex.I * s - x

theorem pole_ne {s : ℝ} (hs : 0 < s) (x : ℝ) : poleDen s x ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  simp [poleDen] at he
  exact hs.ne' he

namespace Levels

variable (L : Levels A)

def D (s : ℝ) : Matrix (I × I) (I × I) ℂ := (Complex.I * s) • (1 : Matrix _ _ ℂ) - L.gen

def R (s : ℝ) : Matrix (I × I) (I × I) ℂ :=
  diagonal fun t => (poleDen s (L.freq t))⁻¹

theorem D_eq (s : ℝ) : L.D s = diagonal (fun t => poleDen s (L.freq t)) := by
  ext i j
  by_cases h : i=j <;> simp [D,gen,h,poleDen]

theorem RD {s : ℝ} (hs : 0 < s) : L.R s * L.D s = 1 := by
  rw [D_eq,R,diagonal_mul_diagonal]
  simp only [inv_mul_cancel₀ (pole_ne hs _),diagonal_one]

theorem DR {s : ℝ} (hs : 0 < s) : L.D s * L.R s = 1 := by
  rw [D_eq,R,diagonal_mul_diagonal]
  simp only [mul_inv_cancel₀ (pole_ne hs _),diagonal_one]

variable {V : Type} [Fintype V] {J : V → V → ℝ} {s : ℝ}
  {X Y U W : Matrix (I × I) V ℂ}

theorem eq_right (hx : L.gen * X = -(X * hopping J) + W) :
    L.D s * X = X * freeA J s - W := by
  change _ = X * ((Complex.I * s) • (1 : Matrix V V ℂ) + hopping J) - W
  rw [D,Matrix.sub_mul,hx,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one]
  abel

theorem eq_left (hj : ∀ i j, J i j = J j i) (hy : L.gen * Y = -(Y * hopping J) + U) :
    Yᴴ * L.D s = freeA J s * Yᴴ - Uᴴ := by
  have hh := congrArg Matrix.conjTranspose hy
  rw [conjTranspose_mul,gen_adj,conjTranspose_add,conjTranspose_neg,conjTranspose_mul,
    hopping_adj hj] at hh
  change _ = ((Complex.I * s) • (1 : Matrix V V ℂ) + hopping J) * Yᴴ - Uᴴ
  rw [D,Matrix.mul_sub,hh,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one]
  abel

theorem resolvent_X (hj : ∀ i j, J i j = J j i) (hs : 0 < s)
    (hx : L.gen * X = -(X * hopping J) + W) :
    L.R s * X = X * freeR J s + L.R s * W * freeR J s := by
  have he := congrArg (fun Z => L.R s * Z * freeR J s) (L.eq_right (s := s) hx)
  rw [← Matrix.mul_assoc,L.RD hs,Matrix.one_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc _ (X * freeA J s),
    Matrix.mul_assoc X,free_right hj hs,Matrix.mul_one] at he
  rw [he]
  abel

theorem resolvent_Y (hj : ∀ i j, J i j = J j i) (hs : 0 < s)
    (hy : L.gen * Y = -(Y * hopping J) + U) :
    Yᴴ * L.R s = freeR J s * Yᴴ + freeR J s * Uᴴ * L.R s := by
  have he := congrArg (fun Z => freeR J s * Z * L.R s) (L.eq_left (s := s) hj hy)
  rw [Matrix.mul_assoc _ (Yᴴ * _),Matrix.mul_assoc Yᴴ,L.DR hs,Matrix.mul_one,Matrix.mul_sub,Matrix.sub_mul,
    ← Matrix.mul_assoc (freeR J s) (freeA J s),free_left hj hs,Matrix.one_mul] at he
  rw [he]
  abel

theorem twice (hj : ∀ i j, J i j = J j i) (hs : 0 < s)
    (hx : L.gen * X = -(X * hopping J) + W)
    (hy : L.gen * Y = -(Y * hopping J) + U) :
    Yᴴ * L.R s * X = (Yᴴ * X) * freeR J s +
      freeR J s * (Yᴴ * W) * freeR J s +
      freeR J s * Uᴴ * L.R s * W * freeR J s := by
  rw [Matrix.mul_assoc,L.resolvent_X hj hs hx,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,L.resolvent_Y hj hs hy,Matrix.add_mul,Matrix.add_mul,← Matrix.mul_assoc (freeR J s) Yᴴ]
  abel

end Levels

end Kondo
