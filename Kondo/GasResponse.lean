module

public import Kondo.GasBalance

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

open Kondo.Wick

variable {X P I M : Type}

variable [Fintype X] {J : X → Dir → ℝ} {φ : X → ℝ} {F L : X → X → ℝ}
  {A B : Series X} {s : List X}

/-- Component true is the state in the field. Component false is the
normalized difference from zero field. Only the field term couples them. -/
structure Response (J : X → Dir → ℝ) (F L : X → X → ℝ) where
  val : Bool → Series X
  field : Bool → X → ℝ
  law : ∀ q, Balance J F L (val q)
  slot : ∀ q x f, val q (used x f) =
    field q x • val true (addAt x none f) + vertexOp J x (val q) f

/-- The mark identity is unchanged when purely electronic vertices are inserted. -/
structure BaseResponse (J : X → Dir → ℝ) (F L : X → X → ℝ) where
  val : Bool → Series X
  field : Bool → X → ℝ
  skew : ∀ q, SkewState (val q)
  slot : ∀ q x f, val q (used x f) =
    field q x • val true (addAt x none f) + vertexOp J x (val q) f

def BaseResponse.Exact (r : BaseResponse J F L) :=
  ∀ q, Balance J F L (r.val q)

def Response.raw (r : Response J F L) : BaseResponse J F L :=
  ⟨r.val,r.field,fun q => (r.law q).skew,r.slot⟩

theorem Response.exact (r : Response J F L) : r.raw.Exact := r.law

def PhysicalSlot.response (ha : PhysicalSlot J φ A) (hb : PhysicalSlot J 0 B)
    (ka : Balance J F L A) (kb : Balance J F L B) (c : ℝ) : Response J F L where
  val q := if q then A else c • (A-B)
  field q := if q then φ else c • φ
  law q := by cases q; exact (ka.sub kb).scale c; exact ka
  slot q x f := by
    cases q
    · simp only [Bool.false_eq_true,↓reduceIte,LinearMap.smul_apply,LinearMap.sub_apply,ha x f,hb x f,
        Pi.zero_apply,zero_smul,zero_add,map_smul,map_sub,Pi.smul_apply,smul_eq_mul,mul_smul,
        smul_sub,smul_add]
      abel
    exact ha x f

def response (hs : Surface s) (J : X → Dir → ℝ) (φ : X → ℝ) (F L : X → X → ℝ)
    (a b c : ℝ) : Response J F L :=
  PhysicalSlot.response (A := a • sumState s J φ F L) (B := b • sumState s J 0 F L)
    ((sum_used hs).scale a) ((sum_used hs).scale b)
    ((balance hs).scale a) ((balance hs).scale b) c

end Gas

end Kondo
