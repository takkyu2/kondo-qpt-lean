module

public import Kondo.Budget
public import Kondo.Scatter

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B C F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}


namespace Tariff

def w (d : Tariff) (I : Pattern V) := weight d.x d.q I
def edge (d : Tariff) (a b : Tag) := rate d.x d.q a * rate d.x d.q b
def remote (d : Tariff) (I : Pattern V) (i j : V) :=
  ∏ k ∈ (univ.erase i).erase j, rate d.x d.q (I k)

theorem Valid.factor (v : d.Valid) (V : Type) [Fintype V] : Factor (d.w (V := V)) :=
  weight_factor V v.hx v.q_pos

theorem Valid.nonneg (v : d.Valid) (I : Pattern V) : 0 ≤ d.w I := (v.factor V).nn _

theorem Valid.rate_pos (v : d.Valid) (a : Tag) : 0 < rate d.x d.q a := by
  unfold rate
  split
  · exact v.hx
  split
  · exact v.q_pos
  · exact zero_lt_one

theorem Valid.remote_nn (v : d.Valid) (I : Pattern V) (i j : V) :
    0 ≤ d.remote I i j := prod_nonneg fun _ _ => (v.rate_pos _).le

theorem Valid.edge_nn (v : d.Valid) (a b : Tag) : 0 ≤ d.edge a b :=
  (mul_pos (v.rate_pos _) (v.rate_pos _)).le

theorem w_split (d : Tariff) (I : Pattern V) (h : i ≠ j) :
    d.w I = d.remote I i j * d.edge (I i) (I j) := by
  rw [w,weight_prod,← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase _ _ (show j ∈ univ.erase i by simp [Ne.symm h]),remote,edge]
  ring

theorem remote_update (d : Tariff) (I : Pattern V) (i j : V) (a b : Tag) :
    d.remote (Function.update (Function.update I i a) j b) i j = d.remote I i j := by
  apply prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (mem_erase.mp hk).1,
    Function.update_of_ne (mem_erase.mp (mem_erase.mp hk).2).1]

end Tariff

def Periphery (i j : V) (I : Pattern V) (A : Op V) : Prop :=
  ∀ k, k ≠ i → k ≠ j → partAt k (I k) * A = A

theorem kept_at (ha : block I * A = A) (i : V) : partAt i (I i) * A = A := by
  conv_lhs => rw [← ha]
  rw [← mul_assoc,partAt_block,ite_eq_left rfl,ha]

theorem kept_P (ha : block I * A = A) (hi : I i = 0) : P i * A = A := by
  simpa only [hi,partAt_zero] using kept_at ha i

theorem kept_T (ha : block I * A = A) (hi : I i = 1) : T i * A = A := by
  simpa only [hi,partAt_one] using kept_at ha i

theorem kept_Q (ha : block I * A = A) (hi : I i = 2) : Q i * A = A := by
  simpa only [hi,partAt_two] using kept_at ha i

theorem kept_occ (ha : block I * A = A) (hi : I i ≠ 2) : occ i * A = A := by
  have he : I i = 0 ∨ I i = 1 := by
    generalize I i = a at hi ⊢
    fin_cases a <;> simp_all
  rcases he with ht|ht
  · calc
      _ = occ i * (P i * A) := by rw [kept_P ha ht]
      _ = _ := by rw [← mul_assoc,occ_P,kept_P ha ht]
  · calc
      _ = occ i * (T i * A) := by rw [kept_T ha ht]
      _ = _ := by rw [← mul_assoc,occ_T,kept_T ha ht]

theorem bond_far (ho : Function.Injective o) (i j : V) (ha : block I * A = A) :
    Periphery i j I (bond o i j * A) := by
  intro k hi hj
  have hc : bond o i j * partAt k (I k) = partAt k (I k) * bond o i j :=
    inside_bond ho i j k (by simp [hi,hj]) _ _ (even_graded (part_even (I k)))
  rw [← mul_assoc,← hc,mul_assoc,kept_at ha k]

theorem Periphery.swap (ha : Periphery i j I A) : Periphery j i I A :=
  fun k hk hl => ha k hl hk

theorem Periphery.keep (ha : Periphery i j I A) (Y : Atom) :
    Periphery i j I (atSite i Y * A) := by
  intro k hi hj
  rw [← mul_assoc,show partAt k (I k) * atSite i Y = atSite i Y * partAt k (I k) from
    disjoint_sites hi _ _,mul_assoc,ha k hi hj]

theorem Periphery.column (ha : Periphery i j I A)
    {u v : Tag} (hu : partAt i u * A = A) (hv : partAt j v * A = A) :
    block (Function.update (Function.update I i u) j v) * A = A := by
  apply recover_block
  intro k
  by_cases hkj : k = j
  · simpa only [hkj,Function.update_self]
  rw [Function.update_of_ne hkj]
  by_cases hki : k = i
  · simpa only [hki,Function.update_self]
  rw [Function.update_of_ne hki]
  exact ha k hki hkj

theorem bond_to_Q (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i ≠ 2) : Q i * (bond o i j * A) = bond o i j * A := by
  rw [← mul_assoc,bond_Q ho h,mul_assoc,kept_occ ha hi]

theorem bond_to_occ (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 2) : occ i * (bond o i j * A) = bond o i j * A := by
  rw [← mul_assoc,bond_occ ho h,mul_assoc,kept_Q ha hi]

end Kondo
