module

public import Kondo.GasVertex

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

def Surface (s : List X) := s.Nodup ∧ ∀ x, x ∈ s

def sumState (s : List X) (J : X → Dir → ℝ) (φ : X → ℝ) (F L : X → X → ℝ) : Series X :=
  (input J φ).build (mixed F L) s

structure Balance (J : X → Dir → ℝ) (F L : X → X → ℝ) (A : Series X) : Prop where
  skew : SkewState A
  eq : ∀ z, (root (mixed F L) z).comp A = ∑ x, (input J 0).link (mixed F L) z x A

theorem balance (hs : Surface s) : Balance J F L (sumState s J φ F L) where
  skew := (input J φ).skew_build (mixed F L) (mixed_skew F L) s
  eq z := by
    rw [sumState,Data.root_build _ _ _ (mixed_skew F L) hs.1,
      show s.toFinset = univ by ext x; simp [hs.2 x]]
    simp_rw [input_link]

theorem Balance.scale (h : Balance J F L A) (c : ℝ) : Balance J F L (c • A) where
  skew f U V R := by
    simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,h.skew f U V R]
    exact mul_left_comm _ _ _
  eq z := by
    rw [LinearMap.comp_smul,h.eq,Finset.smul_sum]
    simp only [map_smul]

theorem Balance.sub (h : Balance J F L A) (k : Balance J F L B) :
    Balance J F L (A-B) where
  skew f U V R := by
    simp only [LinearMap.sub_apply,Pi.sub_apply,h.skew f U V R,k.skew f U V R,mul_sub]
  eq z := by
    rw [LinearMap.comp_sub,h.eq,k.eq,← Finset.sum_sub_distrib]
    simp only [map_sub]

def PhysicalSlot (J : X → Dir → ℝ) (φ : X → ℝ) (A : Series X) :=
  ∀ x f, A (used x f) = φ x • A (addAt x none f) + vertexOp J x A f

omit [Fintype X] in
theorem sum_used (hs : Surface s) : PhysicalSlot J φ (sumState s J φ F L) := by
  intro x f
  have he := (input J φ).used_build (mixed F L) (mixed_skew F L) hs.1 x
  rw [ite_eq_left (hs.2 x)] at he
  rw [← input_put]
  exact DFunLike.congr_fun he f

omit [Fintype X] in
theorem PhysicalSlot.scale (h : PhysicalSlot J φ A) (c : ℝ) :
    PhysicalSlot J φ (c • A) := by
  intro x f
  simp only [LinearMap.smul_apply,h x f,map_smul,smul_add]
  rw [smul_comm]

end Gas

end Kondo
