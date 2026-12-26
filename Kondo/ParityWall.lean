module

public import Kondo.HalfOrder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

open Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

def allP (W : Type) [Fintype W] : Op W := tensorOp fun _ => diagonal parity

theorem pp : diagonal parity * diagonal parity = (1 : Atom) := by
  rw [diagonal_mul_diagonal]
  simp only [local_parity_sq,diagonal_one]

theorem allPP : allP W * allP W = 1 := by
  simp only [allP,tensorOp_mul,pp,tensorOp_one]

theorem allP_t : (allP W)ᵀ = allP W := by
  simp only [allP,tensorOp_trans,diagonal_transpose]

theorem allP_jw (o : W → ℕ) (i : W) : jw o i * allP W = allP W * jw o i :=
  jw_tensor_even o i _ (fun _ => rfl)

theorem allP_anticomm (o : W → ℕ) (i : W) (s : Bool) :
    allP W * c o i s = -(c o i s * allP W) := by
  have hm : allP W * atSite i (lower s) = -(atSite i (lower s) * allP W) := by
    rw [allP,tensor_local,local_tensor,local_parity]
    let A := Function.update (fun _ : W => diagonal parity) i (lower s * diagonal parity)
    have ha : Function.update (fun _ : W => diagonal parity) i (-(lower s * diagonal parity)) =
        Function.update A i ((-1 : ℝ) • A i) := by simp [A]
    rw [ha,tensor_scale,neg_one_smul]
  rw [c,← Matrix.mul_assoc,← allP_jw,Matrix.mul_assoc,hm,mul_neg,Matrix.mul_assoc]

theorem rev_string (o : W → ℕ) (ho : Function.Injective o) (i : W) :
    tensorOp (fun j => if o i < o j then diagonal parity else 1) =
      allP W * jw o i * atSite i (diagonal parity) := by
  rw [allP,jw_tensor,← tensorOp_local,tensorOp_mul,tensorOp_mul]
  congr 1
  funext j
  rcases lt_trichotomy (o i) (o j) with hl | he | hg
  · have hn : j ≠ i := fun h => hl.ne (congrArg o h.symm)
    simp only [hl,not_lt.mpr hl.le,hn,↓reduceIte,mul_one]
  · simp only [ho he,lt_self_iff_false,↓reduceIte,mul_one,pp]
  · have hn : j ≠ i := fun h => hg.ne (congrArg o h)
    simp only [hg,not_lt.mpr hg.le,hn,↓reduceIte,mul_one,pp]

theorem raw_jl (i : W) (v : Config V → ℝ) :
    raw h (jw (priority h) (l i) *ᵥ v) =
      (allP W * jw (ordering W) i * atSite i (diagonal parity)) * raw h v := by
  rw [jw_tensor,raw_tensor]
  simp only [Function.comp_def,desc,not_lt.mpr (before h i _).le,↓reduceIte,
    tensorOp_one,transpose_one,mul_one,rev_string _ (ordering_injective W)]

theorem raw_jr (i : W) (v : Config V → ℝ) :
    raw h (jw (priority h) (r i) *ᵥ v) = allP W * raw h v * jw (ordering W) i := by
  rw [jw_tensor,raw_tensor]
  simp only [Function.comp_def,asc,before,↓reduceIte,← jw_tensor,jw_trans,allP]

end Clifford

end Kondo
