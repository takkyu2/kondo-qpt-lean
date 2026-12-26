module

public import Kondo.TableLocal
public import Kondo.TablePauli

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ}

variable {X : Type} (π : X → V)

def atom (m : Mono) := m.coeff • pauli m.tag
def packet (U : V → Mono) : Op V := tensorOp (fun i => atom (U i))

theorem atom_left (p : Tag) (m : Mono) :
    atom (Mono.left p m) = pauli p * atom m := by
  simp only [atom,Mono.left,mul_smul_comm,pauli_mul,smul_smul,mul_comm]

@[simp] theorem packet_empty : packet (emptyPacket V) = 1 := by
  simp [packet,emptyPacket,Mono.one,atom]

theorem packet_attach (x : X) (m : Mark) (U : V → Mono) :
    packet (attach π x m U) = atSite (π x) (pauli (spinTag m)) * packet U := by
  rw [packet,packet,local_tensor]
  congr 1
  funext i
  by_cases he : i = π x
  · simp [he,attach,atom_left]
  simp [he,attach,Function.update_of_ne]

theorem packet_zero (U : V → Mono) (h : ∀ i, (U i).tag = 0) :
    packet U = packetTrace U • (1 : Op V) := by
  rw [packet,packetTrace,← tensorOp_one]
  ext x y
  simp only [tensorOp_apply,atom,h,pauli_zero,Matrix.smul_apply,smul_eq_mul,
    Mono.tr,↓reduceIte,prod_mul_distrib]

theorem packet_anti (U : V → Mono) (i : V) (h : (U i).tag ≠ 0) :
    ∃ p, atSite i (pauli p) * atSite i (pauli p) = 1 ∧
      atSite i (pauli p) * packet U = -(packet U * atSite i (pauli p)) := by
  obtain ⟨p,hp,ha⟩ := anti_tag h
  refine ⟨p,by rw [← lift_mul,hp,lift_one],?_⟩
  have he : pauli p * atom (U i) = (-1:ℝ) • (atom (U i) * pauli p) := by
    rw [atom,mul_smul_comm,ha,smul_neg,smul_mul_assoc,neg_one_smul]
  rw [packet,local_tensor,tensor_local,he]
  let C := Function.update (fun j => atom (U j)) i (atom (U i) * pauli p)
  have ht := tensor_scale (A := C) (i := i) (-1)
  symm
  exact (by simpa only [C,Function.update_self,Function.update_idem,neg_one_smul] using ht.symm)

end Gas

end Kondo
