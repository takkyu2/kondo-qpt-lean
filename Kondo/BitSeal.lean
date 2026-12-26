module

public import Kondo.BitBlock
public import Kondo.BitExp

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {T I D : Type} [Fintype T] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

/-- Recording each fermionic channel at most once in a half interval. -/
def record (o : T → ℕ) (A : Matrix I I ℝ) (C : T → Matrix I I ℝ) :=
  (1 : Mat T) ⊗ₖ A + ∑ i, mode o i true ⊗ₖ C i

def half (o : T → ℕ) (A : Matrix I I ℝ) (C : T → Matrix I I ℝ) (t : ℝ) :=
  exp (t • record o A C) * port I (down T)

def transfer (o : T → ℕ) (A : Matrix I I ℝ) (C : T → Matrix I I ℝ) (t : ℝ) (w : T → ℝ) :=
  (half o A C t)ᵀ * ink I w univ * half o A C t

def glue (R : Bits T → Matrix D I ℝ) := ∑ x, R x * (port I x)ᵀ

omit [Fintype D] [DecidableEq D] in
theorem glue_col (R : Bits T → Matrix D I ℝ) (x : Bits T) : glue R * port I x = R x := by
  rw [glue,Matrix.sum_mul]
  have h (y : Bits T) : R y * (port I y)ᵀ * port I x = if y=x then R y else 0 := by
    rw [Matrix.mul_assoc,port_id]
    split <;> simp
  simp [h]

omit [DecidableEq D] in
theorem glue_orth {R : Bits T → Matrix D I ℝ}
    (h : ∀ x y, (R x)ᵀ * R y = if x=y then 1 else 0) :
    (glue R)ᵀ * glue R = 1 := by
  apply port_ext
  intro y
  apply port_rows
  intro x
  rw [Matrix.one_mul,port_id,Matrix.mul_assoc,glue_col,← Matrix.mul_assoc,
    ← Matrix.transpose_mul,glue_col,h]

theorem trace_transport {R : Matrix D (Bits T × I) ℝ}
    {o : T → ℕ} {A : Matrix I I ℝ} {C : T → Matrix I I ℝ}
    {G Z : Matrix D D ℝ} {w : T → ℝ} {V : Matrix D I ℝ}
    (hi : R * port I (down T) = V) (hv : Vᵀ * V = 1)
    (hg : G * R = R * record o A C)
    (hw : Rᵀ * Z * R = ink I w univ)
    (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    let M := exp (t • G) * (V * Vᵀ)
    trace ((Mᵀ * Z * M)^n) = trace ((transfer o A C t w)^n) := by
  have hh : exp (t • G) * (V * Vᵀ) = R * half o A C t * Vᵀ := by
    rw [half,← Matrix.mul_assoc R,← inter_exp hg,Matrix.mul_assoc _ R,hi,Matrix.mul_assoc]
  dsimp only
  rw [hh,transpose_mul,transpose_transpose,transpose_mul,← port_trace hv _ n hn,transfer,← hw]
  simp only [Matrix.mul_assoc]

end Pulse

end Kondo
