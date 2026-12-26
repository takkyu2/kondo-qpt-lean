module

public import Kondo.Bridge

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

theorem pairM_ext (X Y : ArrayM V) (h : ∀ Z, pairM Z X = pairM Z Y) : X = Y := by
  ext s i j
  have t := h (fun r => Matrix.of fun a b => if s = r then
    if i = a then if j = b then 1 else 0 else 0 else 0)
  simp [pairM_entry,ite_mul] at t
  exact t

theorem trace_adjoint {I : Type} [Fintype I] [DecidableEq I] (X Y L R : Matrix I I ℝ) (t : ℝ) :
    trace ((t • (L * X * R))ᵀ * Y) = trace (Xᵀ * (t • (Lᵀ * Y * Rᵀ))) := by
  simp only [transpose_smul,transpose_mul,smul_mul_assoc,mul_smul_comm,trace_smul,mul_assoc]
  rw [trace_mul_comm]
  simp only [mul_assoc]

variable (hp : ∀ i, η i * η i = 1)
include hp

theorem off_transpose (o : V → ℕ) (A : Op V) (L R : Mat V) (t : ℝ)
    (ha : ∀ v s, wave o η (A *ᵥ v) s = t • (L * wave o η v s * R))
    (v : Config V → ℝ) (s : Bits V) :
    wave o η (Aᵀ *ᵥ v) s = t • (Lᵀ * wave o η v s * Rᵀ) := by
  suffices he : wave o η (Aᵀ *ᵥ v) = fun s => t • (Lᵀ * wave o η v s * Rᵀ) from congrFun he s
  apply pairM_ext
  intro X
  obtain ⟨w,rfl⟩ : ∃ w, wave o η w = X := ⟨_,wave_join hp o _⟩
  rw [wave_pair hp,dotProduct_mulVec,← mulVec_transpose,transpose_transpose,← wave_pair hp o]
  exact sum_congr rfl fun i _ => by rw [ha]; exact trace_adjoint _ _ _ _ _

theorem wave_upT (ho : Function.Injective o) (i : V) (v : Config V → ℝ) (s : Bits V) :
    wave o η ((c o i false)ᵀ *ᵥ v) s = mode o i true * (stripe V * wave o η v s) := by
  have hh := off_transpose hp o (c o i false) (stripe V * mode o i false) 1 1
    (by intro w r; rw [wave_up hp ho,one_smul,mul_one,mul_assoc]) v s
  simpa only [transpose_mul,mode_trans,Bool.not_false,stripe_trans,transpose_one,mul_one,one_smul,mul_assoc]
    using hh

theorem wave_downT (ho : Function.Injective o) (i : V) (v : Config V → ℝ) (s : Bits V) :
    wave o η ((c o i true)ᵀ *ᵥ v) s = η i • (stripe V * (wave o η v s * mode o i true)) := by
  have hh := off_transpose hp o (c o i true) (stripe V) (mode o i false) (η i)
    (by intro w r; rw [wave_down hp ho,mul_assoc]) v s
  simpa only [mode_trans,Bool.not_false,stripe_trans,mul_assoc] using hh

theorem hop_up (ho : Function.Injective o) (i j : V) (v : Config V → ℝ) (s : Bits V) :
    wave o η (((c o i false)ᵀ * c o j false) *ᵥ v) s =
      mode o i true * mode o j false * wave o η v s := by
  rw [← mulVec_mulVec,wave_upT hp ho,wave_up hp ho,← mul_assoc (stripe V),stripe_sq,
    one_mul,mul_assoc]

theorem hop_down (ho : Function.Injective o) (hne : i ≠ j) (hopp : η i * η j = -1)
    (v : Config V → ℝ) (s : Bits V) :
    wave o η (((c o i true)ᵀ * c o j true) *ᵥ v) s =
      wave o η v s * (mode o i true * mode o j false) := by
  rw [← mulVec_mulVec,wave_downT hp ho,wave_down hp ho,smul_mul_assoc,mul_smul_comm,
    smul_smul,hopp,neg_smul,one_smul,← mul_assoc (stripe V),← mul_assoc (stripe V),
    stripe_sq,one_mul,mul_assoc,mode_opp ho (Ne.symm hne),mul_neg,neg_neg]

theorem exchange_up (ho : Function.Injective o) (i : V) (v : Config V → ℝ) (s : Bits V) :
    wave o η (atSite i raiseC *ᵥ v) s =
      η i • (mode o i true * wave o η v s * mode o i false) := by
  rw [raiseC,← pair_here o,← mulVec_mulVec,wave_upT hp ho,wave_down hp ho,
    mul_smul_comm,mul_smul_comm,← mul_assoc (stripe V),stripe_sq,one_mul,mul_assoc]

theorem exchange_down (ho : Function.Injective o) (i : V) (v : Config V → ℝ) (s : Bits V) :
    wave o η (atSite i raiseCᵀ *ᵥ v) s =
      η i • (mode o i false * wave o η v s * mode o i true) := by
  have hh := off_transpose hp o (atSite i raiseC) (mode o i true) (mode o i false) (η i)
    (exchange_up hp ho i) v s
  simpa only [lift_transpose,mode_trans,Bool.not_false,Bool.not_true] using hh

end Fold
end Kondo
