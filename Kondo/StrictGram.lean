module

public import Kondo.LevelGap

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

variable {e : ℝ} {X Y P N : Panels V} {s a b : Bits V}

open scoped MatrixOrder Matrix.Norms.L2Operator

theorem gram_null {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (he : trace (A*B) = 0) : A * B = 0 := by
  let U := CFC.sqrt A
  let W := CFC.sqrt B
  have hu : U * U = A := CFC.sqrt_mul_sqrt_self _ ha.nonneg
  have hw : W * W = B := CFC.sqrt_mul_sqrt_self _ hb.nonneg
  have ht : (U * W)ᴴ * (U * W) = W * A * W := by
    have hs : Uᴴ = U := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
    have hs' : Wᴴ = W := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
    rw [conjTranspose_mul,hs,hs',← mul_assoc,mul_assoc W,hu]
  have hz : U*W = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [ht,mul_assoc,trace_mul_comm,mul_assoc,hw,he]
  rw [← hu,← hw,mul_assoc,← mul_assoc U W,hz,zero_mul,mul_zero]

def duplicate (Z : ArrayM V) (s : Bits V) := twin (Z s)

omit [Fintype V] in
theorem pane_dup (Z : ArrayM V) (p q : Bool) :
    pane (duplicate Z) p q = if p = q then Z else 0 := by
  ext s a b
  by_cases h : p = q <;> simp [pane,sliceM,duplicate,twin,h]

theorem twin_pos {A : Mat V} (ha : A.PosSemidef) : (twin A).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact isHermitian_iff_isSymm.mpr (by
      show (twin A)ᵀ = twin A
      rw [twin_trans,real_pos_trans ha])
  intro x
  rw [star_trivial,dotProduct,Fintype.sum_prod_type]
  exact sum_nonneg fun p _ => by
    simp only [twin_apply]
    exact real_pos ha (fun i => x (p,i))

theorem Floor.dup (F : Floor o J η g u e) (hv : H o J g u *ᵥ v = e • v)
    (hp : PositiveWave o η v) : Cone o J g u e (duplicate (wave o η v)) := by
  refine ⟨fun s => twin_pos (hp s),panels_ext fun p q => ?_⟩
  rw [pane_penalty,pane_dup]
  change _ = 0
  split
  · rw [← wave_H F.inj F.bp,hv,map_smul,sub_self]
  rw [pane_zero,smul_zero,sub_zero]

theorem strict_diagonal (F : Floor o J η g u e) (hc : ∀ i j, Reach J i j)
    (hv : H o J g u *ᵥ v = e • v) (hp : PositiveWave o η v) (hn : pole o η v ≠ 0)
    (h : central s a) : 0 < wave o η v s a a := by
  have C := F.dup hv hp
  apply lt_of_le_of_ne (hp s).diag_nonneg
  intro hz
  have hd : Dead (duplicate (wave o η v)) s a :=
    C.diag_dead fun p => by simp [duplicate,at_twin,hz]
  have hh := dead_iff.mp ((C.central F hc h).mp hd) true (true,full V)
  exact hn (by simpa [pole,duplicate,at_twin] using hh)

theorem strict_product (F : Floor o J η g u e) (hc : ∀ i j, Reach J i j)
    (hv : H o J g u *ᵥ v = e • v) (hp : PositiveWave o η v) (hn : pole o η v ≠ 0)
    (h : central s a) {B : Mat V} (hb : B.PosSemidef) (ha : B a a ≠ 0) :
    0 < trace (wave o η v s * B) := by
  apply lt_of_le_of_ne (pos_product (hp s) hb)
  intro hz
  have hmul := gram_null (hp s) hb hz.symm
  let x : Bool × Bits V → ℝ := fun k => B k.2 a
  have hzero : duplicate (wave o η v) s *ᵥ x = 0 := by
    funext ⟨p,i⟩
    rw [duplicate,twin_apply]
    exact congrArg (fun A : Mat V => A i a) hmul
  have he := congrFun ((F.dup hv hp).select F hzero a) (true,a)
  have hy : wave o η v s a a * B a a = 0 := by
    simpa [duplicate,twin_apply,selectBit,x,mulVec,dotProduct,Fintype.sum_prod_type,at_twin]
      using he
  exact mul_ne_zero (strict_diagonal F hc hv hp hn h).ne' ha hy

end Fold
end Kondo
