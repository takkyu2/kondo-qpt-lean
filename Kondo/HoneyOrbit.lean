module

public import Kondo.Orbit

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {L : ℕ}

def centerHoney (x : Honey L) : Equiv.Perm (Honey L) where
  toFun y := (y.1 ^^ x.1,
    if x.1 then x.2.1 - y.2.1 else y.2.1 - x.2.1,
    if x.1 then x.2.2 - y.2.2 else y.2.2 - x.2.2)
  invFun y := (y.1 ^^ x.1,
    if x.1 then x.2.1 - y.2.1 else y.2.1 + x.2.1,
    if x.1 then x.2.2 - y.2.2 else y.2.2 + x.2.2)
  left_inv := by intro y; cases x.1 <;> simp
  right_inv := by intro y; cases x.1 <;> simp

theorem center_step (x y : Honey L) (a : Fin 3) :
    honeyStep (centerHoney x y) a = centerHoney x (honeyStep y a) := by
  cases hx : x.1 <;> cases hy : y.1 <;> fin_cases a <;>
    simp [centerHoney,honeyStep,hx,hy] <;> abel

/-- At an A vertex the affine reflections exchange edge 0 with edge a. -/
def steer (a : Fin 3) (x : Honey L) : Honey L :=
  let t := -x.2.1 - x.2.2 - (if x.1 then 1 else 0)
  (x.1, if a = 1 then t else x.2.1, if a = 2 then t else x.2.2)

theorem steer_twice (a : Fin 3) (x : Honey L) : steer a (steer a x) = x := by
  rcases x with ⟨s,u,v⟩
  fin_cases a <;> simp [steer] <;> abel

def steerHoney (a : Fin 3) : Equiv.Perm (Honey L) :=
  ⟨steer a,steer a,steer_twice a,steer_twice a⟩

theorem steer_step (a : Fin 3) (y : Honey L) (b : Fin 3) :
    honeyStep (steerHoney a y) (Equiv.swap 0 a b) = steerHoney a (honeyStep y b) := by
  cases hy : y.1 <;> fin_cases a <;> fin_cases b <;>
    simp [steerHoney,steer,honeyStep,hy,Equiv.swap_apply_def] <;> abel

def honeyMotion (x : Honey L) (a : Fin 3) : Motion (honeyJ L) :=
  signedBondMotion honeyStep (fun _ _ => 1) ((centerHoney x).trans (steerHoney a))
    (Equiv.swap 0 a) (fun _ => 1) (by simp)
    (fun i b => by simp only [Equiv.trans_apply,steer_step,center_step]) (by simp)

def honeyOrigin (L : ℕ) : Honey L := (false,0,0)

theorem honey_shell (L : ℕ) : Shell (honeyJ L) honeyStep := by
  refine ⟨honey_symm,honey_zero,honey_inj,?_,bonds_cover _ _,?_⟩
  · intro i a; rw [honeyJ,bonds_at _ _ i (honey_inj i),abs_one]
  apply transitive_at (honeyOrigin L) 0
  intro i a
  have hc : centerHoney i i = honeyOrigin L := by simp [centerHoney,honeyOrigin]
  have hs : steerHoney a (honeyOrigin L) = honeyOrigin L := by simp [steerHoney,steer,honeyOrigin]
  refine ⟨honeyMotion i a,?_,?_⟩
  · change steerHoney a (centerHoney i i) = _
    rw [hc,hs]
  · change steerHoney a (centerHoney i (honeyStep i a)) = _
    rw [← center_step,← steer_step,hc,hs,Equiv.swap_apply_right]

end Kondo
