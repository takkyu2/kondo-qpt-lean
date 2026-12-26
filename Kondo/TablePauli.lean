module

public import Kondo.GasTag
public import Kondo.CapState
public import Kondo.Field
public import Kondo.Tensor
public import Kondo.FlipLeg

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

def px : Atom := raiseS + raiseSᵀ
def pz : Atom := (2:ℝ) • locZ
def bit (A : Atom) (a : Fin 2) := if a = 1 then A else 1
def pauli (p : Tag) := bit px p.1 * bit pz p.2

theorem px_sq : px * px = 1 := by
  have hi : raiseS * raiseS = 0 := by simp +decide [raiseS,add_mul,mul_add,E_mul]
  have hj : raiseSᵀ * raiseSᵀ = 0 := by rw [← transpose_mul,hi,transpose_zero]
  simp only [px,mul_add,add_mul,hi,hj,add_zero,zero_add]
  exact (add_comm _ _).trans car_spin

theorem pz_sq : pz * pz = 1 := by
  rw [pz,smul_mul_assoc,mul_smul_comm,z_square,smul_smul,smul_smul]
  norm_num

theorem px_pz : px * pz = raiseSᵀ - raiseS := by
  rw [px,pz,z_diag,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]
  simp +decide [raiseS,transpose_add,mul_add,add_mul,mul_sub,E_mul]

theorem pz_px : pz * px = -(px*pz) := by
  have h := congrArg Matrix.transpose px_pz
  have hx : pxᵀ = px := by simp [px,add_comm]
  have hz : pzᵀ = pz := by simp [pz]
  rw [transpose_mul,hz,hx,transpose_sub,transpose_transpose] at h
  rw [h,px_pz,neg_sub]

theorem bit_add {A : Atom} (h : A*A = 1) (a b : Fin 2) :
    bit A a * bit A b = bit A (a+b) := by
  fin_cases a <;> fin_cases b <;> norm_num [bit,h]

theorem bit_swap (p q : Tag) :
    bit pz p.2 * bit px q.1 = cross p q • (bit px q.1 * bit pz p.2) := by
  by_cases hp : p.2 = 1 <;> by_cases hq : q.1 = 1 <;> simp [bit,hp,hq,cross,pz_px]

@[simp] theorem pauli_zero : pauli 0 = 1 := by simp [pauli,bit]

theorem pauli_mul (p q : Tag) : pauli p * pauli q = cross p q • pauli (p+q) := by
  simp only [pauli,Prod.fst_add,Prod.snd_add]
  rw [mul_assoc,← mul_assoc (bit pz _),bit_swap,smul_mul_assoc,mul_smul_comm,mul_assoc (bit px q.1),
    bit_add pz_sq,← mul_assoc,bit_add px_sq]

theorem anti_tag {p : Tag} (hp : p ≠ 0) :
    ∃ q : Tag, pauli q * pauli q = 1 ∧ pauli q * pauli p = -(pauli p * pauli q) := by
  suffices ∃ q : Tag, cross q q = 1 ∧ cross q p = -cross p q by
    obtain ⟨q,he,ha⟩ := this
    exact ⟨q,by rw [pauli_mul,he,one_smul,tag_self,pauli_zero],
      by rw [pauli_mul,ha,neg_smul,add_comm,← pauli_mul]⟩
  by_cases h : p.1 = 1
  · exact ⟨(0,1),by norm_num [cross],by norm_num [cross,h]⟩
  have ht : p.2 = 1 := by
    obtain ⟨a,b⟩ := p
    fin_cases a <;> fin_cases b <;> revert hp h <;> decide
  exact ⟨(1,0),by norm_num [cross],by norm_num [cross,ht]⟩

end Gas

end Kondo
