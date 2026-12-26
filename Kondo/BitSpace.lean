module

public import Kondo.BitCross
public import Kondo.BitMask

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {T U I : Type} [Fintype T] [Fintype U] [Fintype I] [DecidableEq I]
  {l r : U → T} (h : Function.Bijective (Sum.elim l r))
variable {D : Type} [Fintype D] [DecidableEq D] {M : Matrix (I × I) D ℝ}
    {K E F L : Duo I} {A B : Matrix D D ℝ} {d w : T → ℝ}

def frame (l r : U → T) (K : Duo I) (M : Matrix (I × I) D ℝ) (x : Bits T) :=
  doublePort I l r x * (mask K x * M)

include h in
omit [Fintype D] in
theorem frame_orth (hm : Mᵀ * M = 1) (hk : K*K = 1) (ht : Kᵀ = K) (x y : Bits T) :
    (frame l r K M x)ᵀ * frame l r K M y = if x=y then 1 else 0 := by
  rw [frame,frame,Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ (doublePort I l r y),
    double_orth h]
  split
  · subst y
    rw [Matrix.one_mul,Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ (mask K x),
      mask_orth hk ht,Matrix.one_mul,hm]
  simp

omit [DecidableEq D] in
theorem frame_vac (hm : M * Mᵀ = 1) (K : Duo I) (l r : U → T) :
    frame l r K M (down T) * (frame l r K M (down T))ᵀ = seed U I := by
  rw [frame,mask_down,Matrix.one_mul,Matrix.transpose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc M,hm,Matrix.one_mul]
  exact seed_double _ _

include h in
omit [Fintype D] [DecidableEq D] in
theorem frame_ink (w : T → ℝ) (K : Duo I) (M : Matrix (I × I) D ℝ) (x : Bits T) :
    (ink I (w ∘ l) univ ⊗ₖ ink I (w ∘ r) univ) * frame l r K M x =
    switches x w • frame l r K M x := by
  rw [frame,← Matrix.mul_assoc,double_ink h,Matrix.smul_mul]

omit [DecidableEq D] in
theorem frame_base {G : Duo (Bits U × I)}
    (he : E*K = K*E) (hf : F*K = -(K*F)) (ha : M * A = (E+F)*M)
    (hg : ∀ x, G * doublePort I l r x = doublePort I l r x * (E+sProd x • F)) (x : Bits T) :
    G * frame l r K M x = frame l r K M x * A := by
  rw [frame,← Matrix.mul_assoc,hg,Matrix.mul_assoc,mask_motion he hf ha]
  simp only [Matrix.mul_assoc]

omit [DecidableEq D] in
theorem frame_leg {J : Duo (Bits U × I)} {i : T} {s b c : ℝ}
    (hk : K*K = 1) (hd : d i*d i = 1) (hb : M * B = d i • (K * L * M))
    (x : Bits T) (hs : L * mask K x = s • (mask K x * L))
    (hj : J * doublePort I l r x = if x i then 0 else
      c • (doublePort I l r (flip i x) * L))
    (hc : x i = false → c * s = b) :
    J * frame l r K M x = if x i then 0 else
      (b*d i) • (frame l r K M (flip i x) * B) := by
  rw [frame,← Matrix.mul_assoc,hj]
  split
  · simp
  rename_i hi
  rw [Matrix.smul_mul,Matrix.mul_assoc,mask_leg hk hd hb x i hs,Matrix.mul_smul,smul_smul,
    ← mul_assoc,hc (by simpa using hi),frame]
  simp only [Matrix.mul_assoc]

end Pulse

end Kondo
