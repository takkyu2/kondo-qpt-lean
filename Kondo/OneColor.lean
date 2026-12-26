module

public import Kondo.Adjoints
public import Kondo.Free

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

def colorHop (o : V → ℕ) (J : V → V → ℝ) : Mat V :=
  -∑ i, ∑ j, J i j • (mode o i true * mode o j false)

def shift (g u : ℝ) (i : V) (s : Bits V) : Mat V :=
  diagonal fun a => (g/2)*zval (s i)*zval (a i)+(u/2)*num (a i)

def side (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (s : Bits V) :=
  colorHop o J + ∑ i, shift g u i s

def swapAt (o : V → ℕ) (s : Bits V) (i : V) : Mat V := mode o i (!(s i))

def swapTerm (o : V → ℕ) (s : Bits V) (i : V) (X : ArrayM V) :=
  swapAt o s i * X (flip i s) * (swapAt o s i)ᵀ

def repel (s : Bits V) (i : V) (X : ArrayM V) :=
  occ i * X s * occ i

theorem swap_rev (o : V → ℕ) (s : Bits V) (i : V) :
    swapAt o (flip i s) i = (swapAt o s i)ᵀ := by
  simp [swapAt,mode_trans]

theorem colorHop_symm (o : V → ℕ) (hs : ∀ i j, J i j = J j i) :
    (colorHop o J)ᵀ = colorHop o J := by
  simp only [colorHop,transpose_neg,transpose_sum,transpose_smul,transpose_mul,
    mode_trans,Bool.not_false,Bool.not_true]
  rw [sum_comm]
  exact congrArg Neg.neg (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i])

theorem side_symm (o : V → ℕ) (g u : ℝ) (hs : ∀ i j, J i j = J j i) (s : Bits V) :
    (side o J g u s)ᵀ = side o J g u s := by
  simp only [side,transpose_add,colorHop_symm o hs,transpose_sum,shift,diagonal_transpose]

theorem hop_both (ho : Function.Injective o) (hb : bipartite J η)
    (i j : V) (v : Config V → ℝ) (s : Bits V) :
    wave o η ((∑ t, J i j • ((c o i t)ᵀ * c o j t)) *ᵥ v) s =
      J i j • (mode o i true * mode o j false) * wave o η v s +
        wave o η v s * (J i j • (mode o i true * mode o j false)) := by
  by_cases h : J i j = 0
  · simp [h]
  have hn : η i * η j = -1 := by rw [hb.2 i j h,neg_mul,hb.1]
  have he : i ≠ j := by
    rintro rfl
    rw [hb.1] at hn
    norm_num at hn
  simp only [Fintype.sum_bool,add_mulVec,smul_mulVec,map_add,map_smul,Pi.add_apply,
    Pi.smul_apply,hop_up hb.1 ho,hop_down hb.1 ho he hn,smul_mul_assoc,mul_smul_comm]
  exact add_comm _ _

theorem wave_hop (ho : Function.Injective o) (hb : bipartite J η)
    (v : Config V → ℝ) (s : Bits V) :
    wave o η (kinetic o J *ᵥ v) s = colorHop o J * wave o η v s +
      wave o η v s * colorHop o J := by
  have h := fun i j => hop_both ho hb i j v s
  simp only [Matrix.sum_mulVec,map_sum,Finset.sum_apply] at h
  simp only [kinetic,neg_mulVec,Matrix.sum_mulVec,map_neg,map_sum,Pi.neg_apply,
    Finset.sum_apply,h,colorHop,neg_mul,mul_neg,Finset.sum_mul,
    Finset.mul_sum,sum_add_distrib,neg_add]

theorem flip_term (ho : Function.Injective o) (hp : ∀ i, η i * η i = 1) (i : V)
    (v : Config V → ℝ) (s : Bits V) :
    wave o η (atSite i (raiseC * raiseSᵀ + raiseCᵀ * raiseS) *ᵥ v) s =
      -swapTerm o s i (wave o η v) := by
  simp only [lift_add,lift_mul,add_mulVec,← mulVec_mulVec,map_add,Pi.add_apply,
    exchange_up hp ho,exchange_down hp ho,wave_raise hp,wave_lower hp,swapTerm,
    swapAt,mode_trans]
  cases h : s i <;> simp [smul_smul,hp]

theorem atom_cost (o : V → ℕ) (η : V → ℝ) (g u : ℝ) (i : V)
    (v : Config V → ℝ) (s : Bits V) :
    wave o η (atSite i (g • (elZ*locZ) + (u/2) • (charge*charge)) *ᵥ v) s =
      shift g u i s * wave o η v s + wave o η v s * shift g u i s -
        u • repel s i (wave o η v) := by
  ext a b
  simp only [lift_add,lift_smul,lift_mul,add_mulVec,smul_mulVec,← mulVec_mulVec,
    map_add,map_smul,Pi.add_apply,Pi.smul_apply,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,wave_el,wave_z,wave_q,shift,repel,occ,
    diagonal_mul,mul_diagonal,zval]
  cases a i <;> cases b i <;> simp [num] <;> ring

theorem wave_atom (ho : Function.Injective o) (hp : ∀ i, η i * η i = 1) (g u : ℝ)
    (i : V) (v : Config V → ℝ) (s : Bits V) :
    wave o η (atSite i (g • exchange + (u/2) • (charge*charge)) *ᵥ v) s =
      shift g u i s * wave o η v s + wave o η v s * shift g u i s -
        u • repel s i (wave o η v) - (g/2) • swapTerm o s i (wave o η v) := by
  rw [exchange,smul_add,smul_smul,show g*(1/2) = g/2 by ring,
    add_right_comm,lift_add,add_mulVec,map_add,Pi.add_apply,atom_cost,
    lift_smul,smul_mulVec,map_smul,Pi.smul_apply,flip_term ho hp,smul_neg,sub_eq_add_neg]
  abel

/-- The transformed Hamiltonian on the full Fock space. The labels of the
matrix family are spin configurations, common to its row and column. -/
def action (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (X : ArrayM V) (s : Bits V) :=
  side o J g u s * X s + X s * side o J g u s -
    (∑ i, u • repel s i X) - ∑ i, (g/2) • swapTerm o s i X

theorem wave_H (ho : Function.Injective o) (hb : bipartite J η) (g u : ℝ)
    (v : Config V → ℝ) :
    wave o η (H o J g u *ᵥ v) = action o J g u (wave o η v) := by
  funext s
  simp only [H,add_mulVec,Matrix.sum_mulVec,map_add,map_sum,Pi.add_apply,Finset.sum_apply,
    wave_hop ho hb,wave_atom ho hb.1,sum_sub_distrib,sum_add_distrib,action,side,
    add_mul,mul_add,Finset.sum_mul,Finset.mul_sum]
  abel

end Fold
end Kondo
