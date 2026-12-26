module

public import Kondo.Positive

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

variable {e : ℝ} {X Y P N : Panels V} {s a b : Bits V}

section Null

variable {I D : Type} [Fintype I] [Fintype D] {A B : Matrix I I ℝ} {x : I → ℝ}

omit [Fintype I] in
theorem sum_pos (T : D → Matrix I I ℝ) (ht : ∀ i, (T i).PosSemidef) :
    (∑ i, T i).PosSemidef := by
  classical
  induction (univ : Finset D) using Finset.induction_on with
  | empty => rw [sum_empty]; exact PosSemidef.zero
  | @insert i S hi ih => rw [sum_insert hi]; exact (ht i).add ih

theorem sum_null (T : D → Matrix I I ℝ) (ht : ∀ i, (T i).PosSemidef)
    (h : (∑ i, T i) *ᵥ x = 0) (i : D) : T i *ᵥ x = 0 := by
  have he := (real_null (sum_pos T ht)).mpr h
  rw [Matrix.sum_mulVec,dotProduct_sum] at he
  exact (real_null (ht i)).mp ((sum_eq_zero_iff_of_nonneg
    (fun j _ => real_pos (ht j) x)).mp he i (mem_univ _))

theorem null_lift (ha : A.PosSemidef) (R : Matrix I I ℝ)
    (h : (R * A * Rᵀ) *ᵥ x = 0) : A *ᵥ (Rᵀ *ᵥ x) = 0 := by
  have he := (real_null (transport_pos ha R)).mpr h
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose] at he
  exact (real_null ha).mp he

theorem null_equation {L : Matrix I I ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (he : L*A + A*L - B = e • A) (hx : A *ᵥ x = 0) :
    B *ᵥ x = 0 ∧ A *ᵥ (L *ᵥ x) = 0 := by
  have hv := congrArg (fun M : Matrix I I ℝ => M *ᵥ x) he
  simp only [sub_mulVec,add_mulVec,← mulVec_mulVec,hx,mulVec_zero,zero_add,
    smul_mulVec,smul_zero,sub_eq_zero] at hv
  have hh : B *ᵥ x = 0 := by
    apply (real_null hb).mp
    rw [← hv,dotProduct_mulVec,← mulVec_transpose,real_pos_trans ha,hx,zero_dotProduct]
  exact ⟨hh,hv.trans hh⟩

end Null

namespace Cone

variable (F : Floor o J η g u e) (C : Cone o J g u e X)
  {x : Bool × Bits V → ℝ}
include F C

theorem stable (hx : X s *ᵥ x = 0) :
    X s *ᵥ (twin (side o J g u s) *ᵥ x) = 0 ∧
      ∀ i, X (flip i s) *ᵥ ((twin (swapAt o s i))ᵀ *ᵥ x) = 0 := by
  let A (i : V) := u • (twin (occ i) * X s * (twin (occ i))ᵀ)
  let B (i : V) := (g/2) • (twin (swapAt o s i) * X (flip i s) * (twin (swapAt o s i))ᵀ)
  have ha (i : V) : (A i).PosSemidef :=
    (transport_pos (C.pos s) _).smul F.rep
  have hg := half_pos F.coupling
  have hb (i : V) : (B i).PosSemidef :=
    (transport_pos (C.pos (flip i s)) _).smul hg.le
  have he := congrFun (sub_eq_zero.mp C.eig) s
  rw [amplified,sub_sub,← sum_add_distrib] at he
  have hs (i : V) := (ha i).add (hb i)
  obtain ⟨hv,hw⟩ := null_equation (C.pos s) (sum_pos _ hs) he hx
  refine ⟨hw,fun i => ?_⟩
  have hi := (real_null (hs i)).mpr (sum_null _ hs hv i)
  rw [add_mulVec,dotProduct_add] at hi
  have hz : B i *ᵥ x = 0 := (real_null (hb i)).mp
    (by linarith only [hi,real_pos (ha i) x,real_pos (hb i) x])
  unfold B at hz
  rw [smul_mulVec] at hz
  exact null_lift (C.pos (flip i s)) _ ((smul_eq_zero.mp hz).resolve_left hg.ne')

theorem stable_occ (hx : X s *ᵥ x = 0) (i : V) :
    X s *ᵥ (twin (occ i) *ᵥ x) = 0 := by
  have hv := (C.stable F hx).2 i
  have hw := (C.stable F hv).2 i
  rw [flip_twice,swap_rev,← twin_trans,transpose_transpose,mulVec_mulVec,mulVec_mulVec,mul_assoc,twin_trans,
    ← twin_product,← mulVec_mulVec,swapAt,mode_trans,Bool.not_not] at hw
  cases he : s i
  · rw [he,Bool.not_false,mode_occ] at hw
    exact hw
  rw [he,Bool.not_true,mode_vac] at hw
  have hr : twin (1-occ i) *ᵥ x = x - twin (occ i) *ᵥ x := by
    funext ⟨p,a⟩
    rw [twin_apply,sub_mulVec,one_mulVec,Pi.sub_apply,Pi.sub_apply,twin_apply]
  rw [hr,mulVec_sub,hx,zero_sub,neg_eq_zero] at hw
  exact hw

end Cone

end Fold
end Kondo
