module

public import Kondo.Staggered

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

variable {e : ℝ} {X Y P N : Panels V} {s a b : Bits V}

theorem diag_mode (o : V → ℕ) (i : V) (t : Bool) (B : Mat V)
    (h : a i = t) : (mode o i t * B * (mode o i t)ᵀ) a a = B (flip i a) (flip i a) := by
  rw [mode_trans,mul_mode,Bool.not_not,ite_eq_left h,mode_mul,ite_eq_left h,← mul_assoc,
    before_sq,one_mul]

theorem once (i j : V) : central (flip i (down V)) (flip j (full V)) := by
  have hp := count_flip (down V) i
  have hq := count_flip (full V) j
  rw [down_count] at hp
  rw [full_count] at hq
  simp only [show down V i = false by rfl,show full V j = true by rfl,
    Bool.false_eq_true,↓reduceIte] at hp hq
  unfold central
  omega

structure PureSpin (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u e : ℝ)
    (v : Config V → ℝ) : Prop where
  low : Floor o J η g u e
  conn : ∀ i j, Reach J i j
  eig : H o J g u *ᵥ v = e • v
  good : PositiveWave o η v
  nonzero : pole o η v ≠ 0

namespace PureSpin

variable (G : PureSpin o J η g u e v)
include G

theorem alive : v ≠ 0 := by
  intro he
  have hh := G.nonzero
  simp [he,pole] at hh

theorem atDiag (h : central s a) : wave o η v s a a ≠ 0 :=
  (strict_diagonal G.low G.conn G.eig G.good G.nonzero h).ne'

theorem cross {w : Config V → ℝ} (hw : PositiveWave o η w) (h : central s a)
    (he : wave o η w s a a ≠ 0) : 0 < v ⬝ᵥ w :=
  G.good.pair hw G.low.bp.1 s (strict_product G.low G.conn G.eig G.good G.nonzero h (hw s) he)

theorem pair_local {w : Config V → ℝ} (i j : V) (hw : PositiveWave o η w)
    (he : wave o η w (down V) (flip j (full V)) (flip j (full V)) ≠ 0) :
    0 < lowerL η i v ⬝ᵥ w := by
  apply (G.good.lowL G.low.bp.1 i).pair hw G.low.bp.1 (down V)
  rw [lowerL_wave G.low.bp.1,ite_eq_right (show ¬down V i = true by simp [down])]
  exact strict_product G.low G.conn G.eig G.good G.nonzero (once i j) (hw _) he

theorem ll (i j : V) : 0 < lowerL η i v ⬝ᵥ lowerL η j v := by
  apply G.pair_local i j (G.good.lowL G.low.bp.1 j)
  rw [lowerL_wave G.low.bp.1,ite_eq_right (show ¬down V j = true by simp [down])]
  exact G.atDiag (once j j)

theorem le (i j : V) : 0 < lowerL η i v ⬝ᵥ lowerE η j v := by
  apply G.pair_local i j (G.good.lowE G.low.inj G.low.bp.1 j)
  rw [lowerE_wave G.low.inj G.low.bp.1,diag_mode _ _ _ _ (by simp [full]),flip_twice]
  exact G.nonzero

theorem ee (i j : V) : 0 < v ⬝ᵥ raiseE η i (lowerE η j v) := by
  have hp := G.low.bp.1
  have ho := G.low.inj
  have hw := (G.good.lowE ho hp j).highE ho hp i
  by_cases h : i = j
  · subst j
    apply G.cross hw (central_pole V)
    rw [raiseE_wave ho hp,diag_mode o i true _ (show full V i = true from rfl),lowerE_wave ho hp,
      diag_mode _ _ _ _ (by simp [full]),flip_twice]
    exact G.nonzero
  apply G.cross hw (once j j)
  rw [raiseE_wave ho hp,diag_mode _ _ _ _ (by simp [h,full]),lowerE_wave ho hp,
    diag_mode _ _ _ _ (by simp [Ne.symm h,full]),flip_commute h,flip_twice]
  exact G.atDiag (once j i)

theorem signs (i j : V) :
    0 < η i * η j * zz (expect v) i j ∧
    η i * η j * expect v (atSite i locZ * atSite j elZ) < 0 ∧
    0 < η i * η j * expect v (atSite i elZ * atSite j elZ) := by
  have hz := G.low.singlet G.conn G.eig
  have hl := G.ll i j
  have hm := G.le i j
  have he := G.ee i j
  simp only [lowerL,lowerE,raiseE,smul_dotProduct,dotProduct_smul,mulVec_smul,smul_eq_mul,
    adj_spin,mulVec_mulVec,singlet_identity hz locZ raiseS locZ raiseS raise_z z_plus,
    singlet_identity hz locZ raiseS elZ raiseC raise_z el_plus,
    singlet_identity hz elZ raiseC elZ raiseC raise_el el_plus] at hl hm he
  simp only [zz,expect_apply,← mul_div_assoc]
  exact ⟨div_pos (by linarith only [hl]) (self_pos G.alive),
    div_neg_of_neg_of_pos (by linarith only [hm]) (self_pos G.alive),
    div_pos (by linarith only [he]) (self_pos G.alive)⟩

end PureSpin

end Fold
end Kondo
