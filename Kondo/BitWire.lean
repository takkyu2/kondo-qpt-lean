module

public import Kondo.PhysLeg

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold Clifford Mirror

variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq I] {o p : T → ℕ}
    {M A B : Matrix I I ℝ} {C E : T → Matrix I I ℝ} {d : T → ℝ}

theorem transport_vac (p : T → ℕ) (B : Matrix I I ℝ) (E : T → Matrix I I ℝ)
    (t : ℝ) (w : T → ℝ) {n : ℕ} (hn : n ≠ 0) :
    let P := port I (down T)
    let F := exp (t • record p B E) * (P * Pᵀ)
    trace ((Fᵀ * ink I w univ * F)^n) = trace ((transfer p B E t w)^n) := by
  exact trace_transport (R := 1) (Matrix.one_mul _) (by simp [port_id])
    (by rw [mul_one,one_mul]) (by rw [transpose_one,one_mul,mul_one]) t hn

theorem relabel (ho : Function.Injective o) (hp : Function.Injective p)
    (hm : Mᵀ * M = 1) (hi : M * Mᵀ = 1) (hd : ∀ i, d i * d i = 1)
    (ha : M * A = B * M) (hc : ∀ i, M * C i = d i • (E i * M))
    (t : ℝ) (w : T → ℝ) {n : ℕ} (hn : n ≠ 0) :
    trace ((transfer o A C t w)^n) = trace ((transfer p B E t w)^n) := by
  let R := fun x : Bits T => port I x * M
  have hr (x y : Bits T) : (R x)ᵀ * R y = if x=y then 1 else 0 := by
    simp only [R,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (port I x)ᵀ (port I y),port_id]
    split <;> simp [hm]
  have hb (x : Bits T) : ((1 : Mat T) ⊗ₖ B) * R x = R x * A := by
    simp only [R,← Matrix.mul_assoc _ (port I x),port_plain,Matrix.mul_assoc,ha]
  have hj (x : Bits T) (i : T) : (mode p i true ⊗ₖ E i) * R x = if x i then 0 else
      (before p i x * d i) • (R (flip i x) * C i) := by
    dsimp only [R]
    rw [← Matrix.mul_assoc,port_mode]
    split
    · simp
    rw [Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc,hc,Matrix.mul_smul,smul_smul,
      mul_assoc,hd,mul_one]
  have hw (x : Bits T) : ink I w univ * R x = switches x w • R x := by
    rw [show R x = port I x * M from rfl,← Matrix.mul_assoc,port_ink,Matrix.smul_mul]
  have h := physical_trace ho hp hd hr hb hj hw t hn
  have h0 : R (down T) * (R (down T))ᵀ = port I (down T) * (port I (down T))ᵀ := by
    dsimp only [R]
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc M,hi,Matrix.one_mul]
  simp only [h0] at h
  exact h.symm.trans (transport_vac p B E t w hn)

end Pulse

end Kondo
