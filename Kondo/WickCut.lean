module

public import Kondo.Cap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I V : Type} [Fintype V] {C : I → I → ℝ}
  {b d r a t : ℝ} {x y : I} {A B W : List I} {G : List I → ℝ}

section Words

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Contract the designated field with one member of an ordered list. -/
def cut (C : I → I → ℝ) (x : I) (A : List I) (f : List I → E) : E :=
  List.rec (motive := fun _ => (List I → E) → E) (fun _ => 0)
    (fun y B ih g => C x y • g B - ih (fun w => g (y::w))) A f

@[simp] theorem cut_nil (C : I → I → ℝ) (x : I) (f : List I → E) :
    cut C x [] f = 0 := rfl

theorem cut_cons (C : I → I → ℝ) (x y : I) (B : List I) (f : List I → E) :
    cut C x (y::B) f = C x y • f B - cut C x B (fun w => f (y::w)) := rfl

theorem cut_join (C : I → I → ℝ) (x : I) (A B : List I) (f : List I → E) :
    cut C x (A++B) f =
      cut C x A (fun w => f (w++B)) + (-1:ℝ)^A.length • cut C x B (fun w => f (A++w)) := by
  induction A generalizing f with
  | nil => simp
  | cons a A ih =>
    rw [List.cons_append,cut_cons,ih,cut_cons,List.length_cons,pow_succ,mul_neg_one,neg_smul]
    simp only [List.cons_append]
    abel

theorem map_cut {D : Type} [AddCommGroup D] [Module ℝ D] (L : E →ₗ[ℝ] D)
    (C : I → I → ℝ) (x : I) (A : List I) (f : List I → E) :
    L (cut C x A f) = cut C x A (fun w => L (f w)) := by
  induction A generalizing f with
  | nil => exact map_zero L
  | cons y A ih => rw [cut_cons,map_sub,map_smul,ih,cut_cons]

theorem cut_congr {f g : List I → E}
    (h : ∀ w : List I, w.length+1 = A.length → f w = g w) : cut C x A f = cut C x A g := by
  induction A generalizing f g with
  | nil => rfl
  | cons y A ih =>
    rw [cut_cons,cut_cons,h A rfl]
    exact congrArg (_ - ·) (ih fun w hw => h (y::w) (by simp [hw]))

theorem cut_factor (C : I → I → ℝ) (x : I) (A : List I) (f : List I → E) (t : ℝ) :
    cut C x A (fun w => t • f w) = t • cut C x A f :=
  (map_cut (t • LinearMap.id) C x A f).symm

end Words

end Wick

end Kondo
