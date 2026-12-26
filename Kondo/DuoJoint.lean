module

public import Kondo.DuoAnti
public import Kondo.DuoCap
public import Kondo.DuoGram

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse



variable {V T : Type} [Fintype V] [Fintype T] {o : T → ℕ}
  {A : Op V} {C : T → Op V} {t k d : ℝ} {i j : T}

def oneGram (A : Op V) (C : T → Op V) (o : T → ℕ) (t : ℝ) (i : T) : Op V :=
  (singletonFlow A C o t i 0)ᵀ * singletonFlow A C o t i 0

def twoGram (A : Op V) (C : T → Op V) (o : T → ℕ) (t : ℝ) (i j : T) : Op V :=
  (doubleFlow A C o t i j 0)ᵀ * doubleFlow A C o t i j 0

theorem gram_defect (ho : Function.Injective o) (ht : 0 ≤ t)
    (hi : ∀ s ∈ Set.Icc (0:ℝ) 1, Cap (moving A C t i s) (21/20))
    (hj : ∀ s ∈ Set.Icc (0:ℝ) 1, Cap (moving A C t j s) (21/20))
    (hij : pairControl A C t i j d) (hji : pairControl A C t j i d) :
    Cap (twoGram A C o t i j - oneGram A C o t i * oneGram A C o t j) (4*t^4*d) := by
  have h0 : (0:ℝ) ∈ Set.Icc 0 1 := Set.left_mem_Icc.mpr zero_le_one
  have h1 := first_cap o ht hi h0
  have h2 := first_cap o ht hj h0
  rw [sub_zero,one_mul] at h1 h2
  have hn := (hij 0 h0 0 h0 false false).1
  apply (duo_defect h1 h2 (second_cap ho ht hi hj) (double_error ho ht hji)
    (anti_single o ht hij false true) (anti_single o ht hij true true)).mono
  linarith only [show 0 ≤ t^4*d by positivity]

end Pulse

end Kondo
