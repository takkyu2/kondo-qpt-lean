module

public import Kondo.Equivariance

@[expose] public section

noncomputable section

open Classical Matrix Finset
open NormedSpace

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {C D : Table V}

def Invariant (o : V → ℕ) (J : V → V → ℝ) (C : Table V) : Prop :=
  ∀ f : Motion J, ∀ I : Pattern V, f.act o (C I) = C (move f.site I)

theorem Invariant.zero (o : V → ℕ) (J : V → V → ℝ) : Invariant o J 0 :=
  fun _ _ => map_zero _

theorem Invariant.add (h : Invariant o J C) (k : Invariant o J D) : Invariant o J (C+D) :=
  fun f I => by simp only [Pi.add_apply,map_add,h f I,k f I]

theorem Invariant.sub (h : Invariant o J C) (k : Invariant o J D) : Invariant o J (C-D) :=
  fun f I => by simp only [Pi.sub_apply,map_sub,h f I,k f I]

theorem Invariant.smul (h : Invariant o J C) (t : ℝ) : Invariant o J (t • C) :=
  fun f I => by simp only [Pi.smul_apply,map_smul,h f I]

theorem Invariant.mid (h : Invariant o J C) (k : Invariant o J D) :
    Invariant o J (Kondo.mid C D) := (h.smul _).add (k.smul _)

theorem closed_invariant (o : V → ℕ) (J : V → V → ℝ) :
    IsClosed {C : Table V | Invariant o J C} := by
  simp only [Invariant,Set.ofPred_forall]
  refine isClosed_iInter fun f => isClosed_iInter fun I => isClosed_eq ?_ (continuous_apply _)
  exact (f.act o).toLinearMap.continuous_of_finiteDimensional.comp (continuous_apply I)

theorem Invariant.total (h : Invariant o J C) (f : Motion J) :
    f.act o (totalC C) = totalC C := by
  simp only [totalC,map_sum,h f]
  exact Equiv.sum_comp (move f.site) C

open scoped Matrix.Norms.Operator in
theorem Motion.on_exp (f : Motion J) (o : V → ℕ) (A : Op V) :
    f.act o (exp A) = exp (f.act o A) :=
  NormedSpace.map_exp (f.act o) (f.act o).toLinearMap.continuous_of_finiteDimensional A

theorem Invariant.dress (ho : Function.Injective o) (h : Invariant o J C) (f : Motion J) :
    f.act o (dressed C (kinetic o J)) = dressed C (kinetic o J) := by
  rw [dressed,Kondo.dress,map_mul,map_mul,f.on_exp,f.on_exp,map_neg,h.total,f.kinetic_fix ho]

theorem Invariant.map (ho : Function.Injective o) (h : Invariant o J C) (g u : ℝ) :
    Invariant o J (kt o J g u C) := by
  intro f I
  by_cases hi : I = 0
  · simp [hi,kt,drive]
  have hm : move f.site I ≠ 0 := by
    simpa only [move_zero] using (move f.site).injective.ne hi
  simp only [kt,drive,ite_eq_right hi,ite_eq_right hm,map_smul,f.on_piece ho,h.dress ho,move_level]

theorem Invariant.size (ho : Function.Injective o) (h : Invariant o J C)
    (f : Motion J) (I : Pattern V) : vacNorm (C (move f.site I)) = vacNorm (C I) := by
  rw [← h f I,f.on_norm ho]

end Kondo
