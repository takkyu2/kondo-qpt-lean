module

public import Kondo.Mask

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

variable {e : ℝ} {X Y P N : Panels V} {s a b : Bits V}

namespace Cone

theorem diag_dead (C : Cone o J g u e X) (hh : ∀ p, X s (p,a) (p,a) = 0) : Dead X s a :=
  dead_iff.mpr (fun p => null_diag (C.pos s) (hh p))

theorem compress (F : Floor o J η g u e) (C : Cone o J g u e P) (D : Cone o J g u e N)
    (ho : P s * N s = 0) (he : ∀ p q, P s (p,a) (q,a) = N s (p,a) (q,a)) :
    Dead P s a ∧ Dead N s a := by
  have hd (p : Bool) : P s (p,a) (p,a) = 0 := by
    let x := N s *ᵥ Pi.single (p,a) 1
    have hn : P s *ᵥ x = 0 := by unfold x; rw [mulVec_mulVec,ho,zero_mulVec]
    have hh := congrFun (C.select F hn a) (p,a)
    have hv : ∑ q, P s (p,a) (q,a) * N s (q,a) (p,a) = 0 := by
      simpa [mulVec,dotProduct,Fintype.sum_prod_type,selectBit,x,Pi.single_apply]
        using hh
    have hl (q : Bool) : N s (q,a) (p,a) = P s (p,a) (q,a) := by
      rw [he]
      exact congrArg (fun A : Double (Bits V) => A (p,a) (q,a)) (real_pos_trans (D.pos s))
    simp_rw [hl] at hv
    exact mul_self_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun q _ => mul_self_nonneg _)).mp hv p (mem_univ _))
  exact ⟨C.diag_dead hd,D.diag_dead (fun p => by rw [← he,hd])⟩

end Cone

structure Splits (o : V → ℕ) (J : V → V → ℝ) (g u e : ℝ) (Z : ArrayM V)
    (P N : Panels V) : Prop where
  left : Cone o J g u e P
  right : Cone o J g u e N
  orth : ∀ s, P s * N s = 0
  eq : P-N = symmetricCopy Z

variable {Z : ArrayM V}

theorem Floor.split (F : Floor o J η g u e) (hv : H o J g u *ᵥ v = e • v) :
    ∃ P N : Panels V, Splits o J g u e (wave o η v) P N := by
  obtain ⟨P,N,C,D,h₁,h₂⟩ := F.positive hv
  exact ⟨P,N,C,D,h₁,h₂⟩

theorem Splits.dead (h : Splits o J g u e Z P N) (F : Floor o J η g u e)
    (hz : Z s a a = 0) : Dead P s a ∧ Dead N s a := by
  apply Cone.compress F h.left h.right (h.orth s)
  intro p q
  apply sub_eq_zero.mp
  change (P-N) s (p,a) (q,a) = _
  rw [h.eq]
  simp [symmetricCopy,hz]

theorem Splits.col (h : Splits o J g u e Z P N) (hd : Dead P s a ∧ Dead N s a)
    (b : Bits V) : Z s b a = 0 := by
  have he := congrArg (fun X : Panels V => X s (true,b) (false,a)) h.eq
  change P s (true,b) (false,a) - N s (true,b) (false,a) = Z s b a at he
  rw [← he,dead_iff.mp hd.1 false _,dead_iff.mp hd.2 false _,sub_zero]

theorem Floor.detect (F : Floor o J η g u e) (hv : H o J g u *ᵥ v = e • v)
    (hz : ∀ s a, wave o η v s a a = 0) : v = 0 := by
  obtain ⟨P,N,h⟩ := F.split hv
  apply wave_inj F.bp.1 o
  rw [map_zero]
  ext s b a
  exact h.col (h.dead F (hz s a)) b

theorem Floor.half (F : Floor o J η g u e) (hv : H o J g u *ᵥ v = e • v) :
    totalQ V *ᵥ v = 0 := by
  apply F.detect
  · rw [mulVec_mulVec,← charge_H,← mulVec_mulVec,hv,mulVec_smul]
  intro s a
  simp only [totalQ,Matrix.sum_mulVec,map_sum,Finset.sum_apply,Matrix.sum_apply,
    wave_q,sub_self,zero_mul,sum_const_zero]

end Fold
end Kondo
