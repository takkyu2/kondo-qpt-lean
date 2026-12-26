module

public import Kondo.WeightedGen
public import Kondo.Bond
public import Kondo.Color

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

/-- Local pair creation in the ordered occupation basis. -/
def pairUp := E 6 4 + E 7 5

theorem pair_formula : pairUp = (lower false)ᵀ * (lower true)ᵀ := by
  simp +decide [pairUp,lower,mul_add,mul_sub,add_mul,E_mul]

theorem pair_generator : Generator pairUp := by
  constructor
  · rw [EvenLocal,parityQ,charge_square]
    simp +decide [pairUp,sub_mul,mul_sub,add_mul,mul_add,E_mul]
    abel
  · simp +decide [pairUp,singlet,mul_sub,add_mul,mul_add,E_mul]
  · simp +decide [pairUp,singlet,sub_mul,add_mul,mul_add,E_mul]

theorem pair_lower (s : Bool) :
    comm pairUp (lower s) = if s then (lower false)ᵀ else -(lower true)ᵀ := by
  cases s <;> simp +decide [comm,pairUp,lower,mul_sub,sub_mul,mul_add,add_mul,E_mul] <;> abel

theorem pair_raise (s : Bool) : comm pairUp (lower s)ᵀ = 0 := by
  cases s <;> simp +decide [comm,pairUp,lower,mul_sub,sub_mul,mul_add,add_mul,E_mul]

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}

theorem pair_car (o : V → ℕ) (η : V → ℝ) (i : V) (s : Bool) :
    comm (weighted η pairUp) (c o i s) =
      η i • (if s then (c o i false)ᵀ else -(c o i true)ᵀ) := by
  rw [c,weighted_odd η pair_generator.even,pair_lower]
  cases s <;> simp [c_trans]

theorem pair_car_trans (o : V → ℕ) (η : V → ℝ) (i : V) (s : Bool) :
    comm (weighted η pairUp) (c o i s)ᵀ = 0 := by
  rw [c_trans,weighted_odd η pair_generator.even,pair_raise]
  simp

theorem pair_link (o : V → ℕ) (η : V → ℝ) (i j : V) :
    comm (weighted η pairUp) (link o i j) =
      η j • ((c o i false)ᵀ * (c o j true)ᵀ - (c o i true)ᵀ * (c o j false)ᵀ) := by
  have ht (X A B : Op V) : comm X (-(A+B)) = -(comm X A + comm X B) := by
    rw [comm,comm,comm,mul_neg,neg_mul,mul_add,add_mul]; abel
  rw [link,Fintype.sum_bool,ht,comm_right,comm_right,pair_car_trans,pair_car_trans,
    pair_car,pair_car]
  simp
  module

theorem pair_bond (ho : Function.Injective o) {i j : V} (h : η i = -η j) :
    comm (weighted η pairUp) (bond o i j) = 0 := by
  have ht (s t : Bool) : (c o j s)ᵀ * (c o i t)ᵀ + (c o i t)ᵀ * (c o j s)ᵀ = 0 := by
    simpa using congrArg Matrix.transpose (car o ho i j t s)
  have hb (X A B : Op V) : comm X (A+B) = comm X A + comm X B := by
    rw [comm,comm,comm,mul_add,add_mul]; abel
  rw [bond,hb,pair_link,pair_link,h,eq_neg_of_add_eq_zero_left (ht false true),
    eq_neg_of_add_eq_zero_left (ht true false)]
  module

theorem pair_kinetic (ho : Function.Injective o) (hs : ∀ i j, J i j = J j i)
    (h : bipartite J η) : Commute (weighted η pairUp) (kinetic o J) := by
  apply comm_eq.mp
  rw [kinetic_bond o hs, comm_sumR]
  refine sum_eq_zero fun i _ => ?_
  rw [comm_sumR]
  refine sum_eq_zero fun j _ => ?_
  rw [comm_smulR]
  by_cases hj : J i j = 0
  · simp [hj]
  rw [pair_bond ho (h.2 _ _ hj),smul_zero]

theorem pair_kinetic_minus (ho : Function.Injective o) (hs : ∀ i j, J i j = J j i)
    (h : bipartite J η) : Commute (weighted η pairUpᵀ) (kinetic o J) := by
  exact show _ * _ = _ * _ by
    simpa only [transpose_mul,weighted_trans,kinetic_trans o J hs] using
      congrArg Matrix.transpose (pair_kinetic ho hs h).symm.eq

end Kondo
