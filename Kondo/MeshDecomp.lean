module

public import Kondo.MeshMix
public import Kondo.MeshMerge
public import Kondo.MeshPrinciple

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {H : Matrix V V ℝ} {E : Levels H} {F G : V → Matrix I I ℝ}

def rho (s e : ℝ) := Real.sqrt (s^2 + e^2)

theorem rho_pos {s : ℝ} (hs : 0 < s) (e : ℝ) : 0 < rho s e := by
  unfold rho
  positivity

theorem rho_sq (s e : ℝ) : rho s e ^ 2 = s^2 + e^2 := Real.sq_sqrt (by positivity)

theorem modal_mass (E : Levels H) (A : Matrix I I ℝ) (s : ℝ) :
    mass (merge A (H*H)) s = modal E (fun k => mass A (rho s (E.e k))) := by
  have he : across I (H*H) = across I H * across I H := by
    rw [across,across,← mul_kronecker_mul,one_mul]
  rw [mass,merge,he,← modal_across I E,← modal_along E A,← modal_one E,
    modal_mul,modal_add,modal_smul,modal_add]
  refine congrArg (modal E) ?_
  funext k
  rw [mass,rho_sq,add_smul,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,← sq]
  abel

variable {n : ℕ} {s : ℝ}

theorem modal_green (E : Levels H) (dt : ℝ) (hs : 0 < s) {K : Matrix V V ℝ}
    (p : Peak (H*H) K) :
    green (merge (lap n dt) (H*H)) s =
      modal E (fun k => green (lap n dt) (rho s (E.e k))) := by
  let M := merge (lap n dt) (H*H)
  let P := modal E (fun k => green (lap n dt) (rho s (E.e k)))
  have hr : mass M s * P = 1 := by
    unfold M
    rw [modal_mass E]
    unfold P
    rw [modal_mul]
    simp only [(lap_peak n dt).right (rho_pos hs _),modal_one]
  have hl : green M s * mass M s = 1 := (merge_peak (lap_peak n dt) p).left hs
  exact calc
    green M s = green M s * (mass M s * P) := by rw [hr,mul_one]
    _ = P := by rw [← mul_assoc,hl,one_mul]

end Mesh

end Kondo
