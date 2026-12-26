module

public import Kondo.QuartSlot
public import Kondo.QuartSlope

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {I X : Type} {G : List I → ℝ} {u : ℝ} {J : X → Dir → ℝ}
  {F L : X → X → ℝ} {φ : X → ℝ} {s : List X} {A : Series X} {B : Series X} [Fintype X]

theorem System.scale (h : System J F L u A) (c : ℝ) : System J F L u (c • A) where
  skew f U V R := by
    simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,h.skew f U V R]
    exact mul_left_comm _ _ _
  root z f := by
    simp only [LinearMap.smul_apply,map_smul,h.root z f,Finset.smul_sum,smul_add]

theorem System.sub (h : System J F L u A) (k : System J F L u B) :
    System J F L u (A-B) where
  skew f U V R := by
    simp only [LinearMap.sub_apply,Pi.sub_apply,h.skew f U V R,k.skew f U V R,mul_sub]
  root z f := by
    simp only [LinearMap.sub_apply,map_sub,h.root z f,k.root z f,Finset.sum_sub_distrib]
    abel

def doubled (ha : PhysicalSlot J φ A) (hb : PhysicalSlot J 0 B)
    (ka : System J F L u A) (kb : System J F L u B) (c : ℝ) : BaseResponse J F L where
  val q := if q then A else c • (A-B)
  field q := if q then φ else c • φ
  skew q := by cases q; exact ((ka.sub kb).scale c).skew; exact ka.skew
  slot q x f := by
    cases q
    · simp only [Bool.false_eq_true,↓reduceIte,LinearMap.smul_apply,LinearMap.sub_apply,ha x f,hb x f,
        Pi.zero_apply,zero_smul,zero_add,map_smul,map_sub,Pi.smul_apply,smul_eq_mul,mul_smul,
        smul_sub,smul_add]
      abel
    exact ha x f

theorem law_doubled (ha : PhysicalSlot J φ A) (hb : PhysicalSlot J 0 B)
    (ka : System J F L u A) (kb : System J F L u B) (c : ℝ) :
    Law u (doubled ha hb ka kb c) := by
  intro q
  cases q
  · exact ((ka.sub kb).scale c).eq
  exact ka.eq

def compareFields (hs : Surface s) (J : X → Dir → ℝ) (φ : X → ℝ) (F L : X → X → ℝ)
    (u a b c : ℝ) : BaseResponse J F L :=
  doubled (A := a • series s J φ F L u) (B := b • series s J 0 F L u)
    ((dressed_slot hs _ _ _ _ _).scale a) ((dressed_slot hs _ _ _ _ _).scale b)
    ((system hs _ _ _ _ _).scale a) ((system hs _ _ _ _ _).scale b) c

theorem law_fields (hs : Surface s) (J : X → Dir → ℝ) (φ : X → ℝ) (F L : X → X → ℝ)
    (u a b c : ℝ) : Law u (compareFields hs J φ F L u a b c) :=
  law_doubled _ _ _ _ _

end Gas.Hub

end Kondo
