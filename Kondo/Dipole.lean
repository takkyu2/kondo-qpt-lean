module

public import Kondo.QuotientCost

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}
  {C D E : Table V} {η : V → ℝ}

variable {K : V → V → ℝ} {g u : ℝ} {M : Type} [Fintype M] {next : V → M → V}


def dipole (i j : V) : Pattern V := fun k => if k = i ∨ k = j then 2 else 0

section
omit [Fintype V]

@[simp] theorem dipole_l (i j : V) : dipole i j i = 2 := by simp [dipole]
@[simp] theorem dipole_r (i j : V) : dipole i j j = 2 := by simp [dipole]

theorem dipole_sym (i j : V) : dipole i j = dipole j i := by
  ext
  simp [dipole,or_comm]

theorem dipole_inj (i : V) : Function.Injective (dipole i) := by
  intro j k he
  have hj := congrFun he j
  have hk := congrFun he k
  by_contra hn
  by_cases ht : j = i
  · have : k ≠ i := ht ▸ Ne.symm hn
    simp [dipole,this,Ne.symm hn] at hk
  simp [dipole,ht,hn] at hj

theorem dipole_nonzero (i j : V) : dipole i j ≠ 0 := by
  intro he
  have := congrFun he i
  simp at this

theorem dipole_cover : dipole i j k ≠ 0 ↔ k = i ∨ k = j := by
  by_cases he : k = i <;> simp [dipole,he]

end

theorem dipole_counts (h : i ≠ j) :
    tCount (dipole i j) = 0 ∧ qCount (dipole i j) = 2 := by
  have ht : modes (dipole i j) 1 = ∅ := by
    ext k
    rw [mem_modes,dipole]
    split <;> simp
  have hq : modes (dipole i j) 2 = {i,j} := by
    ext k
    by_cases he : k = i <;> simp [dipole,he]
  simp [tCount,qCount,ht,hq,h]

theorem dipole_level (g u : ℝ) (h : i ≠ j) :
    level (dipole i j) g u = 3*g/2+u := by
  rw [level,cost,(dipole_counts h).1,(dipole_counts h).2]
  push_cast
  ring

theorem dipole_weight (v : d.Valid) (h : i ≠ j) :
    d.w (dipole i j) = d.y := by
  rw [Tariff.w,weight,(dipole_counts h).1,(dipole_counts h).2,pow_zero,one_mul,v.q_sq]

theorem dipole_hit (ho : Function.Injective o) (h : i ≠ j) :
    block (dipole i j) * (bond o i j * block 0) = bond o i j * block 0 := by
  have hp := bond_far ho i j (block_sq 0)
  apply recover_block
  intro k
  by_cases hi : k = i
  · subst k
    rw [dipole_l,partAt_two]
    exact bond_to_Q ho h (block_sq 0) (by simp)
  by_cases hj : k = j
  · subst k
    rw [dipole_r,partAt_two,bond_symm]
    exact bond_to_Q ho h.symm (block_sq 0) (by simp)
  rw [show dipole i j k = 0 from by simp [dipole,hi,hj]]
  exact hp k hi hj

@[simp] theorem vac_norm_empty (V : Type) [Fintype V] : vacNorm (block (0 : Pattern V)) = 1 := by
  simpa using vnorm_vac (1 : Op V)

theorem dipole_norm (ho : Function.Injective o) (h : i ≠ j) :
    vacNorm (bond o i j * block 0) = 1 := by
  rw [PS_norm ho h (kept_P (block_sq 0) (by simp)),vac_norm_empty]

theorem dipole_miss (ho : Function.Injective o) (h : i ≠ j)
    (hn : I ≠ dipole i j) : block I * (bond o i j * block 0) = 0 := by
  rw [← dipole_hit ho h,← mul_assoc,block_orth hn,zero_mul]

end Kondo
