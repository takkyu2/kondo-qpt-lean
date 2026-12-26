module

public import Kondo.Floor

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

variable {e : ℝ} {X Y P N : Panels V} {s a b : Bits V}

theorem penalty_sub (o : V → ℕ) (J : V → V → ℝ) (g u e : ℝ) (X Y : Panels V) :
    penalty o J g u e (X-Y) = penalty o J g u e X - penalty o J g u e Y := by
  funext s
  simp only [penalty,Pi.sub_apply,amplified,Pi.smul_apply,sub_mul,mul_sub,smul_sub,
    sum_sub_distrib]
  abel

theorem trace_zero_cross {I : Type} [Fintype I] {A B : Matrix I I ℝ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hz : A * B = 0) (L : Matrix I I ℝ) :
    trace (Aᵀ * (L*B+B*L)) = 0 := by
  have hr : B*A = 0 := by
    rw [← real_pos_trans ha,← real_pos_trans hb,← transpose_mul,hz,transpose_zero]
  rw [real_pos_trans ha,mul_add,← mul_assoc,← mul_assoc,hz,zero_mul,add_zero,
    trace_mul_cycle,hr,zero_mul,trace_zero]

theorem orth_cross (X Y : Panels V) (hx : ∀ s, (X s).PosSemidef)
    (hy : ∀ s, (Y s).PosSemidef) (hz : ∀ s, X s * Y s = 0)
    (o : V → ℕ) (J : V → V → ℝ) (e : ℝ) (hg : 0 < g) (hu : 0 ≤ u) :
    pairM X (penalty o J g u e Y) ≤ 0 := by
  apply sum_nonpos
  intro s _
  simp only [penalty,Pi.sub_apply,Pi.smul_apply,amplified,mul_sub,trace_sub,
    trace_zero_cross (hx s) (hy s) (hz s),Finset.mul_sum,trace_sum,mul_smul_comm,
    trace_smul,smul_eq_mul]
  rw [real_pos_trans (hx s),hz,trace_zero,mul_zero,sub_zero]
  exact sub_nonpos.mpr (le_trans (sub_nonpos.mpr
    (sum_nonneg fun i _ => mul_nonneg hu (pos_product (hx s) (transport_pos (hy s) _))))
    (sum_nonneg fun i _ => mul_nonneg (by positivity) (pos_product (hx s)
      (transport_pos (hy (flip i s)) _))))

structure Cone (o : V → ℕ) (J : V → V → ℝ) (g u e : ℝ) (X : Panels V) : Prop where
  pos : ∀ s, (X s).PosSemidef
  eig : penalty o J g u e X = 0

theorem Floor.decompose (F : Floor o J η g u e)
    (hs : ∀ s, (X s)ᵀ = X s) (hm : penalty o J g u e X = 0) :
    ∃ P N : Panels V, Cone o J g u e P ∧ Cone o J g u e N ∧
      (∀ s, P s * N s = 0) ∧ P-N = X := by
  choose P N hp hn ho hd using fun s => decompose_real (hs s)
  have hh : P-N = X := funext hd
  rw [← hh,penalty_sub,sub_eq_zero] at hm
  have ht := F.panels P
  have hhx := orth_cross P N hp hn ho o J e F.coupling F.rep
  rw [← hm] at hhx
  have he := ht.2 (le_antisymm hhx ht.1)
  exact ⟨P,N,⟨hp,he⟩,⟨hn,hm.symm.trans he⟩,ho,hh⟩

theorem Floor.positive (F : Floor o J η g u e) (hv : H o J g u *ᵥ v = e • v) :
    ∃ P N : Panels V, Cone o J g u e P ∧ Cone o J g u e N ∧
      (∀ s, P s * N s = 0) ∧ P-N = symmetricCopy (wave o η v) := by
  apply F.decompose (sym_copy _)
  apply sym_eigen _ F.symm
  rw [← wave_H F.inj F.bp,hv,map_smul]

end Fold
end Kondo
