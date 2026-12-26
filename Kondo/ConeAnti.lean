module

public import Kondo.ConeNest

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

theorem zero_pair_step (A B C : Op V) (h : anti B C = 0)
    (hh : anti (comm A B) C = 0) : anti B (comm A C) = 0 := by
  rw [show anti B (comm A C) = comm A (anti B C) - anti (comm A B) C by
    simp only [comm,anti,add_mul,mul_add,mul_sub,sub_mul,mul_assoc]; abel,h,hh]
  simp [comm]

theorem nest_zero (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (g u : ℝ) (i j : Label V) (m n : ℕ) (h : (reach J ^ (m+n)) i.1 j.1 = 0) :
    anti (Slab.nest (H o J g u) m (leg o i)) (Slab.nest (H o J g u) n (leg o j)) = 0 := by
  induction n generalizing m with
  | zero => exact (nest_apart ho hj g u i j.1 m h).leg j.2.1 j.2.2
  | succ n ih =>
    rw [Slab.nest_outer _ n]
    apply zero_pair_step
    · exact ih m (reach_prev h (.inl rfl))
    rw [← Slab.nest_outer]
    exact ih (m+1) (by rwa [show m+1+n = m+(n+1) by omega])

theorem cap_anti_leg (ho : Function.Injective o) (i j : Label V) :
    Cap (anti (leg o i) (leg o j)) 1 := by
  have h0 : Cap (0 : Op V) 1 := Cap.zero.mono zero_le_one
  have h1 : Cap (1 : Op V) 1 := ⟨zero_le_one,by simp⟩
  have hh (i j : V) (s t : Bool) : Cap (anti (c o i s) (c o j t)ᵀ) 1 := by
    rw [anti,car_mixed o ho]
    split <;> assumption
  rcases i with ⟨p,s,b⟩
  rcases j with ⟨q,t,d⟩
  cases b <;> cases d
  · simpa only [leg,Bool.false_eq_true,↓reduceIte,anti,car o ho] using h0
  · exact hh _ _ _ _
  · simpa only [leg,Bool.false_eq_true,↓reduceIte,anti,add_comm] using hh q p t s
  have he := congrArg Matrix.transpose (car o ho q p t s)
  simp only [transpose_add,transpose_mul,transpose_zero] at he
  change Cap ((c o p s)ᵀ * (c o q t)ᵀ + (c o q t)ᵀ * (c o p s)ᵀ) 1
  rwa [he]

end Pulse

end Kondo
