module

public import Kondo.Dipole

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}
  {C D E : Table V} {η : V → ℝ}

variable {K : V → V → ℝ} {g u : ℝ} {M : Type} [Fintype M] {next : V → M → V}


def seed (o : V → ℕ) (K : V → V → ℝ) (g u : ℝ) : Table V := kt o K g u 0

theorem seed_eq (o : V → ℕ) (K : V → V → ℝ) (g u : ℝ) :
    seed o K g u = drive o g u (kinetic o K) := by
  simp [seed,kt,dressed,totalC]

theorem seed_cluster (ho : Function.Injective o) (K : V → V → ℝ) (g u : ℝ) :
    Cluster o (seed o K g u) := kt_cluster ho (Cluster.zero o)

theorem seed_symmetric (ho : Function.Injective o) (hs : ∀ i j, K i j = K j i)
    (hb : bipartite K η) (g u : ℝ) : SymmetricTable o K η (seed o K g u) :=
  (SymmetricTable.zero o K η).map ho hs hb g u

theorem oriented_support (ho : Function.Injective o)
    (hs : ∀ i j, K i j = K j i) (hz : ∀ i, K i i = 0)
    (hi : I i ≠ 0) : block I * (kinetic o K * block 0) =
    ∑ j, if I = dipole i j then K i j • (bond o i j * block 0) else 0 := by
  let f (j : V) := if I = dipole i j then (K i j/2) • (bond o i j * block 0) else 0
  have he (k l : V) :
      block I * (((K k l / 2) • bond o k l) * block 0) =
      (if i = k then f l else 0) + (if i = l then f k else 0) := by
    by_cases hkl : k = l
    · subst l
      by_cases hk : i = k
      · subst k
        simp [f,hz]
      simp [hk,hz]
    rw [smul_mul_assoc,mul_smul_comm]
    by_cases hk : i = k
    · subst k
      by_cases hp : I = dipole i l
      · subst I
        simp [dipole_hit ho hkl,hkl,f]
      simp [dipole_miss ho hkl hp,hkl,f,hp]
    by_cases hl : i = l
    · subst l
      rw [hs k i,bond_symm]
      by_cases hp : I = dipole i k
      · subst I
        simp [dipole_hit ho hk,hk,f]
      simp [dipole_miss ho hk hp,hk,f,hp]
    have hn : I ≠ dipole k l := by
      rintro rfl
      exact (dipole_cover.mp hi).elim hk hl
    simp [hk,hl,dipole_miss ho hkl hn]
  rw [kinetic_bond o hs]
  simp only [Finset.sum_mul,Finset.mul_sum,he,Finset.sum_add_distrib]
  rw [sum_comm (f := fun k l => if i = k then f l else 0)]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold f
  split
  · rw [← add_smul,add_halves]
  · rw [add_zero]

theorem seed_support (ho : Function.Injective o)
    (hs : ∀ i j, K i j = K j i) (hz : ∀ i, K i i = 0)
    (hi : I i ≠ 0) (g u : ℝ) :
    seed o K g u I * block 0 =
      (-(level I g u)⁻¹) • ∑ j, if I = dipole i j then
        K i j • (bond o i j * block 0) else 0 := by
  have hn : I ≠ 0 := by rintro rfl; exact hi rfl
  rw [seed_eq,drive,ite_eq_right hn,smul_mul_assoc,piece_column,mul_assoc,
    oriented_support ho hs hz hi]

theorem seed_entry (ho : Function.Injective o)
    (hs : ∀ i j, K i j = K j i) (hz : ∀ i, K i i = 0)
    (h : i ≠ j) (g u : ℝ) :
    seed o K g u (dipole i j) * block 0 =
      (-(3*g/2+u)⁻¹ * K i j) • (bond o i j * block 0) := by
  rw [seed_support ho hs hz (i := i) (by simp),dipole_level g u h,sum_eq_single j]
  · rw [ite_eq_left rfl,smul_smul]
  · intro l _ hl
    rw [ite_eq_right (fun e => hl ((dipole_inj i e).symm))]
  · simp

theorem seed_locate (ho : Function.Injective o)
    (hs : ∀ i j, K i j = K j i) (hz : ∀ i, K i i = 0)
    (hi : I i ≠ 0) (hn : seed o K g u I * block 0 ≠ 0) :
    ∃ j, K i j ≠ 0 ∧ I = dipole i j := by
  by_contra! he
  apply hn
  rw [seed_support ho hs hz hi,sum_eq_zero,smul_zero]
  intro j _
  by_cases hj : K i j = 0
  · simp [hj]
  rw [ite_eq_right (he j hj)]

theorem seed_pair (ho : Function.Injective o)
    (hs : ∀ i j, K i j = K j i) (hz : ∀ i, K i i = 0)
    (hi : I i ≠ 0) (hj : I j ≠ 0) (h : i ≠ j) (he : I ≠ dipole i j) :
    seed o K g u I * block 0 = 0 := by
  by_contra hn
  obtain ⟨k,_,rfl⟩ := seed_locate ho hs hz hi hn
  rw [(dipole_cover.mp hj).resolve_left h.symm] at he
  exact he rfl

end Kondo
