module

public import Kondo.BitSeal
public import Kondo.BitLadder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {T I D : Type} [Fintype T] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

variable {o p : T → ℕ} {A : Matrix I I ℝ} {C : T → Matrix I I ℝ}
  {G Z : Matrix D D ℝ} {J : T → Matrix D D ℝ} {w d : T → ℝ}
  {R : Bits T → Matrix D I ℝ} {d' : Bits T → ℝ}

omit [Fintype D] [DecidableEq D] in
theorem port_ink (w : T → ℝ) (x : Bits T) :
    ink I w univ * port I x = switches x w • port I x := by
  rw [ink,dye,port_diag,Matrix.mul_one]
  rfl

omit [DecidableEq D] in
theorem transport_ink (hu : ∀ x, d' x * d' x = (1:ℝ))
    (hr : ∀ x y, (R x)ᵀ * R y = if x=y then 1 else 0)
    (hz : ∀ x, Z * R x = switches x w • R x) :
    let U := glue (fun x => d' x • R x)
    Uᵀ * Z * U = ink I w univ := by
  have hm : Z * glue (fun x => d' x • R x) = glue (fun x => d' x • R x) * ink I w univ := by
    apply port_ext
    intro x
    rw [Matrix.mul_assoc,glue_col,Matrix.mul_smul,hz,Matrix.mul_assoc,port_ink,
      Matrix.mul_smul,glue_col,smul_comm]
  have ho : ∀ x y, (d' x • R x)ᵀ * (d' y • R y) = if x=y then 1 else 0 := by
    intro x y
    rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,hr]
    split
    · subst y; rw [smul_smul,hu,one_smul]
    simp
  dsimp only
  rw [Matrix.mul_assoc,hm,← Matrix.mul_assoc,glue_orth ho,Matrix.one_mul]

omit [DecidableEq D] in
theorem transport_record (hu : ∀ (x : Bits T) i, x i = true →
      before o i x * d' x * d i = before p i x * d' (flip i x))
    (hd : ∀ i, d i * d i = 1)
    (hg : ∀ x, G * R x = R x * A)
    (hj : ∀ x i, J i * R x = if x i then 0 else
      (before p i x * d i) • (R (flip i x) * C i)) :
    let U := glue (fun x => d' x • R x)
    (G + ∑ i, J i) * U = U * record o A C := by
  dsimp only
  apply port_ext
  intro x
  rw [Matrix.mul_assoc,glue_col,Matrix.add_mul,Matrix.sum_mul,Matrix.mul_smul,hg,
    Matrix.mul_assoc,record,Matrix.add_mul,port_plain,Matrix.mul_add,← Matrix.mul_assoc,
    glue_col,Matrix.smul_mul,Matrix.sum_mul,Matrix.mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [Matrix.mul_smul,hj,port_mode]
    split
    · simp
    rename_i hi
    have he := hu (flip i x) i (by simp [hi])
    simp only [before_flip,lt_self_iff_false,↓reduceIte,one_mul,flip_twice] at he
    have hh : d' x * (before p i x * d i) = before o i x * d' (flip i x) := by
      rw [← mul_assoc,mul_comm (d' x),← he,mul_assoc,hd,mul_one]
    rw [Matrix.mul_smul,← Matrix.mul_assoc,glue_col,Matrix.smul_mul,smul_smul,smul_smul,hh]

theorem physical_trace (ho : Function.Injective o) (hp : Function.Injective p)
    (hd : ∀ i, d i * d i = 1)
    (hr : ∀ x y, (R x)ᵀ * R y = if x=y then 1 else 0)
    (hg : ∀ x, G * R x = R x * A)
    (hj : ∀ x i, J i * R x = if x i then 0 else
      (before p i x * d i) • (R (flip i x) * C i))
    (hz : ∀ x, Z * R x = switches x w • R x)
    (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    let V := R (down T)
    let M := exp (t • (G + ∑ i, J i)) * (V * Vᵀ)
    trace ((Mᵀ * Z * M)^n) = trace ((transfer o A C t w)^n) := by
  obtain ⟨u,h0,hu,hs⟩ := phases ho hp hd
  apply trace_transport _ _ (transport_record hs hd hg hj) (transport_ink hu hr hz) t hn
  · rw [glue_col,h0,one_smul]
  · simp only [hr,↓reduceIte]

end Pulse

end Kondo
