module

public import Kondo.FinLaw
public import Kondo.Color
public import Kondo.HoneyOrbit
public import Kondo.CubeOrbit

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

open Fold

theorem torus_path {V : Type} {J : V → V → ℝ} {n : ℕ} [NeZero n] (f : ZMod n → V)
    (h : ∀ x, Reach J (f x) (f (x+1))) (x y : ZMod n) : Reach J (f x) (f y) := by
  have ht (m : ℕ) : Reach J (f x) (f (x+(m:ZMod n))) := by
    induction m with
    | zero => rw [Nat.cast_zero,add_zero]; exact .refl
    | succ m ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact Relation.ReflTransGen.trans ih (h _)
  simpa using ht (y-x).val

theorem walk_honey {L : ℕ} (x : Honey L) (a : Fin 3) :
    Reach (honeyJ L) x (honeyStep x a) :=
  Relation.ReflTransGen.single (fun he => by
    have hn := (honey_shell L).unit x a
    rw [he,abs_zero] at hn
    norm_num at hn)

theorem honey_connected {L : ℕ} (x y : Honey L) : Reach (honeyJ L) x y := by
  obtain ⟨s,a,b⟩ := x
  obtain ⟨t,c,d⟩ := y
  have ha : Reach (honeyJ L) (s,a,b) (false,a,b) := by
    cases s
    · exact .refl
    simpa [honeyStep,Reach] using walk_honey (L := L) (true,a,b) 0
  have hb : Reach (honeyJ L) (false,c,d) (t,c,d) := by
    cases t
    · exact .refl
    simpa [honeyStep,Reach] using walk_honey (L := L) (false,c,d) 0
  have hx : Reach (honeyJ L) (false,a,b) (false,c,b) := by
    apply torus_path (fun r => (false,r,b)) _ a c
    intro r
    apply Relation.ReflTransGen.trans (walk_honey (L := L) (false,r,b) 0)
    simpa [honeyStep,Reach] using walk_honey (L := L) (true,r,b) 1
  have hy : Reach (honeyJ L) (false,c,b) (false,c,d) := by
    apply torus_path (fun r => (false,c,r)) _ b d
    intro r
    apply Relation.ReflTransGen.trans (walk_honey (L := L) (false,c,r) 0)
    simpa [honeyStep,Reach] using walk_honey (L := L) (true,c,r) 2
  exact Relation.ReflTransGen.trans ha (Relation.ReflTransGen.trans hx
    (Relation.ReflTransGen.trans hy hb))

theorem cube_axis {m : ℕ} (x : Cube m) (a : Axis) (y : Period m) :
    Reach (cubeJ m) x (Function.update x a y) := by
  let f (r : Period m) := Function.update x a r
  have he (r : Period m) : step (f r) (a,true) = f (r+1) := by
    ext j
    by_cases hj : j = a <;> simp [step,f,delta,hj]
  have hh (r : Period m) : Reach (cubeJ m) (f r) (f (r+1)) := by
    rw [← he]
    apply Relation.ReflTransGen.single
    intro hz
    have ht := (cube_shell m).unit (f r) (a,true)
    rw [hz,abs_zero] at ht
    norm_num at ht
  simpa [f] using torus_path f hh (x a) y

theorem cube_connected {m : ℕ} (x y : Cube m) : Reach (cubeJ m) x y := by
  have hh (S : Finset Axis) :
      Reach (cubeJ m) x (fun i => if i ∈ S then y i else x i) := by
    induction S using Finset.induction_on with
    | empty => simp only [notMem_empty,↓reduceIte]; exact .refl
    | @insert i S _ ih =>
      apply Relation.ReflTransGen.trans ih
      have he : (fun j => if j ∈ insert i S then y j else x j) =
          Function.update (fun j => if j ∈ S then y j else x j) i (y i) := by
        funext k
        by_cases he : k=i <;> simp [he]
      rw [he]
      exact cube_axis _ _ _
  simpa using hh univ

theorem honey_finite (L : ℕ) (g u : ℝ) (hg : 0 < g) (hu : 0 ≤ u) :
    FiniteLaw (H (ordering _) (honeyJ L) g u) honeyColor := by
  exact bipartite_finite _ _ _ g u (ordering_injective _) honey_symm (honey_bip L)
    honey_connected hg hu

theorem cube_finite (m : ℕ) (g u : ℝ) (hg : 0 < g) (hu : 0 ≤ u) :
    FiniteLaw (H (ordering _) (cubeJ m) g u) cubeColor := by
  exact bipartite_finite _ _ _ g u (ordering_injective _) cube_symm (cube_bip m)
    cube_connected hg hu

end Kondo
