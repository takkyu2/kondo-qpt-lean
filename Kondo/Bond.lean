module

public import Kondo.Channels

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}

/-- Both orientations are counted exactly once per undirected edge. -/
def link (o : V → ℕ) (i j : V) : Op V :=
  -∑ s : Bool, (c o i s)ᵀ * c o j s

def bond (o : V → ℕ) (i j : V) : Op V := link o i j + link o j i

theorem kinetic_link (o : V → ℕ) (J : V → V → ℝ) :
    kinetic o J = ∑ i, ∑ j, J i j • link o i j := by
  simp only [kinetic,link,smul_neg,Finset.smul_sum,Finset.sum_neg_distrib]

theorem kinetic_bond (o : V → ℕ) (hs : ∀ i j, J i j = J j i) :
    kinetic o J = ∑ i, ∑ j, (J i j / 2) • bond o i j := by
  have ht : (∑ i, ∑ j, (J i j / 2) • link o j i) =
      ∑ i, ∑ j, (J i j / 2) • link o i j := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hs i j]
  simp only [bond, smul_add, sum_add_distrib, ht, kinetic_link]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [← add_smul, add_halves]

theorem gamma_link (o : V → ℕ) (i j : V) : Commute (gamma V) (link o i j) := by
  have he (s : Bool) :
      (c o i s)ᵀ * c o j s * gamma V = gamma V * ((c o i s)ᵀ * c o j s) := by
    rw [mul_assoc,gamma_CAR,mul_neg,← mul_assoc,gamma_CT,neg_mul,neg_neg,mul_assoc]
  change _ * _ = _ * _
  simp only [link, mul_neg, neg_mul, Finset.sum_mul, Finset.mul_sum, he]

theorem gamma_bond (o : V → ℕ) (i j : V) : Commute (gamma V) (bond o i j) :=
  (gamma_link o i j).add_right (gamma_link o j i)

theorem inside_link (ho : Function.Injective o) (i j : V) : Inside o {i,j} (link o i j) := by
  intro k hk p X hx
  have hi : i ≠ k := fun h => hk (by simp [h])
  have hj : j ≠ k := fun h => hk (by simp [h])
  have he (s : Bool) : (c o i s)ᵀ * c o j s * place o k p X =
      place o k p X * ((c o i s)ᵀ * c o j s) := by
    change (place o i true (lower s))ᵀ * place o j true (lower s) * _ =
      _ * ((place o i true (lower s))ᵀ * place o j true (lower s))
    rw [place_trans,mul_assoc,place_swap o ho hj (lower_odd _) hx,mul_smul_comm,← mul_assoc,
      place_swap o ho hi (lower_odd _).transpose hx,smul_mul_assoc,smul_smul,sign_square,
      one_smul,mul_assoc]
  simp only [link,mul_neg,neg_mul,Finset.sum_mul,Finset.mul_sum,he]

theorem inside_bond (ho : Function.Injective o) (i j : V) : Inside o {i,j} (bond o i j) :=
  (inside_link ho i j).add (by simpa [pair_comm] using inside_link ho j i)

theorem control_link (ho : Function.Injective o) (i j : V) : Control 1 (link o i j) 4 := by
  have hs (s : Bool) : Control 1 ((c o i s)ᵀ * c o j s) 2 := by
    have ht := (control_car ho i s).2.compose (control_car ho j s).1 (Real.sqrt_nonneg _)
    rwa [← sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at ht
  simp only [link,Fintype.sum_bool]
  convert ((hs true).add (Factor.flat V) (hs false)).neg using 1
  norm_num

theorem control_bond (ho : Function.Injective o) (i j : V) : Control 1 (bond o i j) 8 := by
  rw [show (8:ℝ) = 4+4 by norm_num]
  exact (control_link ho i j).add (Factor.flat V) (control_link ho j i)

end Kondo
