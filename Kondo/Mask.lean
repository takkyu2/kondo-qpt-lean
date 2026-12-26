module

public import Kondo.Nullity

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

variable {e : ℝ} {X Y P N : Panels V} {s a b : Bits V}

def restrictBits (S : Finset V) (a : Bits V) (x : Bool × Bits V → ℝ)
    (k : Bool × Bits V) : ℝ :=
  if ∀ i ∈ S, a i = k.2 i then x k else 0

def selectBit (a : Bits V) (x : Bool × Bits V → ℝ) (k : Bool × Bits V) : ℝ :=
  if a = k.2 then x k else 0

theorem restrict_insert (S : Finset V) (a : Bits V) (x : Bool × Bits V → ℝ) (i : V) :
    restrictBits (insert i S) a x = if a i then twin (occ i) *ᵥ restrictBits S a x
      else restrictBits S a x - twin (occ i) *ᵥ restrictBits S a x := by
  funext ⟨p,b⟩
  rw [ite_apply,twin_apply,Pi.sub_apply,twin_apply]
  simp only [occ,mulVec_diagonal,restrictBits,forall_mem_insert]
  cases a i <;> cases b i <;> simp [num]

def Dead (X : Panels V) (s a : Bits V) : Prop :=
  ∀ p : Bool, X s *ᵥ Pi.single (p,a) 1 = 0

theorem dead_iff :
    Dead X s a ↔ ∀ p k, X s k (p,a) = 0 := by
  simp [Dead,funext_iff]

namespace Cone

variable (F : Floor o J η g u e) (C : Cone o J g u e X)
    {x : Bool × Bits V → ℝ}
include F C

theorem localized (hx : X s *ᵥ x = 0) (S : Finset V) (a : Bits V) :
    X s *ᵥ restrictBits S a x = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show restrictBits ∅ a x = x by ext; simp [restrictBits]]
    exact hx
  | @insert i S _ ih =>
    rw [restrict_insert]
    split
    · exact C.stable_occ F ih i
    · rw [mulVec_sub,C.stable_occ F ih,ih,sub_zero]

theorem select (hx : X s *ᵥ x = 0) (a : Bits V) :
    X s *ᵥ selectBit a x = 0 := by
  have he : selectBit a x = restrictBits univ a x := by
    ext k
    simp [restrictBits,selectBit,funext_iff]
  rw [he]
  exact C.localized F hx _ _

theorem move_dead {B : Mat V} (p : Bool) (hn : B b a ≠ 0)
    (hx : X s *ᵥ (twin B *ᵥ Pi.single (p,a) 1) = 0) :
    X s *ᵥ Pi.single (p,b) 1 = 0 := by
  have he : selectBit b (twin B *ᵥ Pi.single (p,a) 1) =
      B b a • (Pi.single (p,b) 1 : Bool × Bits V → ℝ) := by
    funext ⟨q,c⟩
    by_cases hb : b = c
    · subst c
      by_cases hq : p = q <;> simp [selectBit,at_twin,hq,eq_comm]
    simp [selectBit,hb,Ne.symm hb]
  have hh := C.select F hx b
  rw [he,mulVec_smul] at hh
  exact (smul_eq_zero.mp hh).resolve_left hn

theorem along (hx : Dead X s a) (hn : side o J g u s b a ≠ 0) : Dead X s b :=
  fun p => C.move_dead F p hn (C.stable F (hx p)).1

theorem across (hx : Dead X s a) (hn : swapAt o s i a b ≠ 0) : Dead X (flip i s) b := by
  intro p
  have hv := (C.stable F (hx p)).2 i
  rw [twin_trans] at hv
  exact C.move_dead F p (B := (swapAt o s i)ᵀ) hn hv

end Cone

end Fold
end Kondo
