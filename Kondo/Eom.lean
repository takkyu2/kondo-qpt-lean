module

public import Kondo.FSum
public import Kondo.Graded

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}

def vertex (g u : ℝ) := g • exchange + (u/2) • (charge * charge)

def localForce (g u : ℝ) (s : Bool) : Atom := comm (lower s) (vertex g u)

def force (o : V → ℕ) (g u : ℝ) (i : V) (s : Bool) : Op V :=
  jw o i * atSite i (localForce g u s)

theorem vertex_even (g u : ℝ) : EvenLocal (vertex g u) := by
  have he := evenP
  have hq := evenQ
  unfold EvenLocal at *
  simp only [vertex,exchange_split,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
    mul_sub,sub_mul,mul_one,one_mul,he,hq]

theorem force_graded (g u : ℝ) (s : Bool) : Graded true (localForce g u s) := by
  have he := vertex_even g u
  unfold EvenLocal at he
  simp only [Graded,sign_true,neg_one_smul,localForce,comm,mul_sub,sub_mul,← mul_assoc]
  rw [local_parity,he,neg_mul,mul_assoc (vertex _ _),local_parity,mul_neg,
    mul_assoc (lower s),he]
  simp only [mul_assoc]
  abel

theorem comm_pair (ho : Function.Injective o) (i j k : V) (s t : Bool) :
    comm (c o i s) ((c o j t)ᵀ * c o k t) =
      if i = j ∧ s = t then c o k t else 0 := by
  have he (A B C : Op V) : comm A (B*C) = (A*B + B*A)*C - B*(A*C + C*A) := by
    simp only [comm,mul_add,add_mul,mul_assoc]
    abel
  rw [he,car_mixed o ho,car o ho,mul_zero,sub_zero]
  split <;> simp

theorem comm_free (ho : Function.Injective o) (i : V) (s : Bool) :
    comm (c o i s) (kinetic o J) = -∑ k, J i k • c o k s := by
  have he (A B : Op V) : comm A (-B) = -comm A B := by simp [comm]; abel
  unfold kinetic
  rw [he]
  simp only [comm_sumR,comm_smulR,comm_pair ho,smul_ite,smul_zero,ite_and]
  simp

theorem comm_H_c (ho : Function.Injective o) (i : V) (s : Bool) :
    comm (c o i s) (H o J g u) =
      -(∑ k, J i k • c o k s) + force o g u i s := by
  have hd (A B C : Op V) : comm A (B+C) = comm A B + comm A C := by
    simp only [comm,mul_add,add_mul]
    abel
  change comm _ (kinetic o J + total V (vertex g u)) = _
  rw [hd,comm_free ho,comm_swap _ (total _ _),total_c (vertex_even _ _),force,localForce,
    comm_swap (lower _),lift_neg,mul_neg]

end Kondo
