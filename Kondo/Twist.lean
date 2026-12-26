module

public import Kondo.Graded

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

/-- Apply a sign precisely at odd electron occupation. -/
def gate (a : Orb) (s : ℝ) := if a.val < 4 then s else 1

theorem gate_sq (a : Orb) {s : ℝ} (h : s*s = 1) : gate a s * gate a s = 1 := by
  unfold gate; split <;> simp [h]

theorem gate_symm (a b : Orb) : gate a (parity b) = gate b (parity a) := by
  unfold gate parity; split_ifs <;> rfl

theorem gate_step {p : Bool} {a b : Orb} {s : ℝ} (hs : s*s = 1)
    (h : parity a = signBit p * parity b) :
    gate a s * gate b s = if p then s else 1 := by
  cases p <;> by_cases ha : a.val < 4 <;> by_cases hb : b.val < 4 <;>
    norm_num [gate,parity,ha,hb,hs] at *

variable {V : Type} [Fintype V] (o r : V → ℕ) (θ : V → ℝ)

def lead (i : V) (x : Config V) := ∏ j, if o j < o i then parity (x j) else 1

def changed (i j : V) (a b : Orb) :=
  if o i < o j ∧ r j < r i then gate a (parity b) else 1

def crossing (i j : V) (q : Orb) (p : Bool) :=
  if o i < o j ∧ r j < r i then (if p then parity q else 1) else 1

def koszul (x : Config V) := ∏ i, ∏ j, changed o r i j (x i) (x j)
def diagonalSign (x : Config V) := (∏ i, gate (x i) (θ i)) * koszul o r x

theorem lead_sq (i : V) (x : Config V) : lead o i x * lead o i x = 1 := by
  rw [lead,← prod_mul_distrib]
  exact prod_eq_one fun _ _ => by split <;> simp [local_parity_sq]

omit [Fintype V] in
theorem changed_sq (i j : V) (a b : Orb) :
    changed o r i j a b * changed o r i j a b = 1 := by
  unfold changed
  split <;> simp [gate_sq _ (local_parity_sq _)]

theorem diagonalSign_sq (hθ : ∀ i, θ i * θ i = 1) (x : Config V) :
    diagonalSign o r θ x * diagonalSign o r θ x = 1 := by
  rw [diagonalSign,koszul,mul_mul_mul_comm,← prod_mul_distrib,← prod_mul_distrib]
  have hg (i : V) := gate_sq (x i) (hθ i)
  simp only [hg,← prod_mul_distrib,changed_sq,prod_const_one,one_mul]

omit [Fintype V] in
theorem changed_left (i j : V) {a b : Orb} (q : Orb) {p : Bool}
    (h : parity a = signBit p * parity b) :
    changed o r i j a q * changed o r i j b q = crossing o r i j q p := by
  unfold changed crossing
  split <;> simp [gate_step (local_parity_sq q) h]

omit [Fintype V] in
theorem changed_right (i j : V) {a b : Orb} (q : Orb) {p : Bool}
    (h : parity a = signBit p * parity b) :
    changed o r i j q a * changed o r i j q b = crossing o r i j q p := by
  unfold changed crossing
  split
  · rw [gate_symm q,gate_symm q,gate_step (local_parity_sq q) h]
  · simp

theorem koszul_step (x : Config V) (i : V) (b : Orb) {p : Bool}
    (h : parity (x i) = signBit p * parity b) :
    koszul o r x * koszul o r (Function.update x i b) =
    (∏ j, crossing o r i j (x j) p) * ∏ j, crossing o r j i (x j) p := by
  let y := Function.update x i b
  have he (k : V) : (∏ j, changed o r k j (x k) (x j) * changed o r k j (y k) (y j)) =
      (if k = i then ∏ j, crossing o r i j (x j) p else 1) * crossing o r k i (x k) p := by
    by_cases hk : k = i
    · subst k
      rw [ite_eq_left rfl,show crossing o r i i (x i) p = 1 by simp [crossing],mul_one]
      apply prod_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j; simp [changed,crossing]
      simp only [y,Function.update_self,Function.update_of_ne hj]
      exact changed_left o r _ _ _ h
    rw [ite_eq_right hk,one_mul,prod_eq_single i]
    · simp only [y,Function.update_self,Function.update_of_ne hk]
      exact changed_right o r _ _ _ h
    · intro j _ hj
      simp only [y,Function.update_of_ne hj,Function.update_of_ne hk,changed_sq]
    · simp
  unfold koszul
  simp only [← prod_mul_distrib,show Function.update x i b = y from rfl,he]
  rw [prod_mul_distrib,prod_ite_eq',ite_eq_left (mem_univ _),prod_mul_distrib]

end Kondo
