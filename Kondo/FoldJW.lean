module

public import Kondo.FoldAtom

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

open Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

variable {t : W → ℝ} (ht : ∀ i, t i*t i = 1)

theorem double_raised (s : Bool) :
    double * (lower s)ᵀ = (-(diagonal parity * (lower s)ᵀ)) * double := by
  rw [parityQ,charge_square]
  cases s <;> simp +decide [double,lower,add_mul,sub_mul,mul_add,mul_sub,neg_mul,
    transpose_add,transpose_sub,E_mul] <;> module

theorem particle_raised {a : ℝ} (ha : a*a = 1) (s : Bool) :
    ((lower s)ᵀ)ᵀ * particle a = particle a * (a • (lower s)ᵀ) := by
  cases s <;> simp +decide [particle,lower,add_mul,sub_mul,mul_add,mul_sub,
    E_mul,transpose_add,transpose_sub,smul_add,smul_sub,smul_smul,ha] <;> module

theorem turn_cl (i : W) (s : Bool) (v : Config V → ℝ) :
    turn h ht (c (priority h) (l i) s *ᵥ v) =
      allP W * c (ordering W) i s * turn h ht v := by
  rw [c,← mulVec_mulVec,turn_jl,turn_l h ht (double_c s),lift_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (atSite i _),← Matrix.mul_assoc (atSite i _),
    ← lift_mul,pp,lift_one,one_mul,c]
  simp only [Matrix.mul_assoc]

theorem turn_al (i : W) (s : Bool) (v : Config V → ℝ) :
    turn h ht ((c (priority h) (l i) s)ᵀ *ᵥ v) =
      -(allP W * (c (ordering W) i s)ᵀ * turn h ht v) := by
  have hneg (A : Atom) : atSite i (-A) = -(atSite i A) := by
    rw [← zero_sub, lift_sub, lift_zero, zero_sub]
  rw [c_trans,← mulVec_mulVec,turn_jl,turn_l h ht (double_raised s),hneg,neg_mul,mul_neg,
    lift_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (atSite i _),← Matrix.mul_assoc (atSite i _),
    ← lift_mul,pp,lift_one,one_mul,c_trans]
  simp only [Matrix.mul_assoc]

theorem turn_cr (i : W) (s : Bool) (v : Config V → ℝ) :
    turn h ht (c (priority h) (r i) s *ᵥ v) =
      t i • (allP W * turn h ht v * c (ordering W) i s) := by
  have hc : (lower s)ᵀ * particle (t i) = particle (t i) * (t i • lower s) := by
    rw [mul_smul_comm,particle_c (ht i)]
  rw [c,← mulVec_mulVec,turn_jr,turn_r h ht i hc,lift_smul,mul_smul_comm,mul_smul_comm,
    smul_mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc (turn h ht v),← jw_here,c]
  simp only [Matrix.mul_assoc]

theorem turn_ar (i : W) (s : Bool) (v : Config V → ℝ) :
    turn h ht ((c (priority h) (r i) s)ᵀ *ᵥ v) =
      t i • (allP W * turn h ht v * (c (ordering W) i s)ᵀ) := by
  rw [c_trans,← mulVec_mulVec,turn_jr,turn_r h ht i (particle_raised (ht i) s),
    lift_smul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc (turn h ht v),
    ← jw_here,c_trans]
  simp only [Matrix.mul_assoc]

end Clifford

end Kondo
