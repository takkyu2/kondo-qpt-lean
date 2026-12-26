module

public import Kondo.TagInk
public import Kondo.TagGen

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] {o : T → ℕ}

def channel (q : T → ℝ) (C : T → Matrix I I ℝ) (i : T) := q i • jump T (C i)

def seed (T I : Type) [Fintype T] [DecidableEq I] : Duo (Bits T × I) :=
  vac T I ⊗ₖ vac T I

theorem concrete (ho : Function.Injective o) (q : T → ℝ)
    (H : Bool → Matrix I I ℝ) (C : T → Matrix I I ℝ) :
    Stage (lower I o) (ink I) (channel q C) (fun a => engine o (H a) C) q
      (fun _ _ => seed T I) := by
  refine ⟨lower_ext ho,weighs _ _,single (fun _ => vac T I),?_,?_,?_⟩
  · intro i a b
    rw [seed,← mul_kronecker_mul,vacant]
    simp
  · intro i j
    rw [channel,mul_smul_comm,smul_mul_assoc,lower_jump,smul_neg]
  · intro a i
    rw [lower_engine ho,channel]

def folded (o : T → ℕ) (q : T → ℝ) (H : Bool → Matrix I I ℝ)
    (C : T → Matrix I I ℝ) (t : ℝ) (a b : Bool) : Duo (Bits T × I) :=
  march (channel q C) (fun a => engine o (H a) C) (fun _ _ => seed T I) t a b

def read (o : T → ℕ) (q : T → ℝ) (H : Bool → Matrix I I ℝ)
    (C : T → Matrix I I ℝ) (t : ℝ) (w : Bool → Bool → T → ℝ) (a b : Bool) : Duo (Bits T × I) :=
  layer (ink I) (folded o q H C t) w a b

theorem trace_bound (ho : Function.Injective o) (q : T → ℝ)
    (H : Bool → Matrix I I ℝ) (C : T → Matrix I I ℝ)
    (x : T → ℝ) (v : Bool → T → ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    let Z := fun a b => trace ((read o q H C t (covers x (rates t q) v) a b)^n)
    (Z false true)^2 ≤ Real.exp (n * (∑ i, (x i)^2)) * (Z false false * Z true true) :=
  (concrete ho q H C).estimate x v ht n

end Pulse

end Kondo
