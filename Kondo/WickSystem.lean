module

public import Kondo.WickDual

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I V D : Type} [Fintype I] [Fintype V] [Fintype D]
  {C : I → I → ℝ} {b r a : ℝ} {G : D → List I → ℝ}

def oddWords (I : Type) [Fintype I] :=
  {w : List I | w.length ≤ Fintype.card I ∧ (-1:ℝ)^w.length = -1}

instance (I : Type) [Fintype I] : Fintype (oddWords I) :=
  ((List.finite_length_le I (Fintype.card I)).subset
    (show oddWords I ⊆ {l : List I | l.length ≤ Fintype.card I} from fun ⦃_⦄ h => h.1)).fintype

abbrev Tip (I D : Type) [Fintype I] := D × ↥(oddWords I)

def remainder (C : I → I → ℝ) (G : List I → ℝ) (x : I) (Y : List I) :=
  G (x::Y) - cut C x Y G

/-- A family of states can be estimated together. The source can
couple different components, for example a state and its field response. -/
structure System (C : I → I → ℝ) (G : D → List I → ℝ) (b r : ℝ) where
  k : D → I → Tip I D → ℝ
  cost : ∀ q x, ∑ i, |k q x i| * (b+r)^i.2.val.length ≤ r/4
  law : ∀ q x Y, G q (x::Y) = cut C x Y (G q) +
    ∑ i, k q x i * G i.1 (i.2.val++Y)

def DualTest (G : D → List I → ℝ) (s : ℝ) (L : (List I → ℝ) →L[ℝ] ℝ) : Prop :=
  ∀ (q : D) (w : List I), (-1:ℝ)^w.length = -1 →
    |L (fun Y => G q (w++Y))| ≤ s^w.length

def Small (C : I → I → ℝ) (G : D → List I → ℝ) (b r : ℝ) : Prop :=
  ∀ q x L, DualTest G (b+r) L → |L (remainder C (G q) x)| ≤ r/4

theorem Small.system (hs : ∀ q, Skew (G q)) (h : Small C G b r)
    (hb : 0 ≤ b) (hr : 0 < r) : Nonempty (System C G b r) := by
  let B := fun i : Tip I D => fun Y : List I => G i.1 (i.2.val++Y)
  let u := fun i : Tip I D => (b+r)^i.2.val.length
  have lift (L : (List I → ℝ) →L[ℝ] ℝ) (hl : ∀ i, |L (B i)| ≤ u i) :
      DualTest G (b+r) L := by
    intro q w hw
    by_cases hn : w.length ≤ Fintype.card I
    · exact hl (q,⟨w,hn,hw⟩)
    have hz : (fun Y => G q (w++Y)) = 0 := by
      funext Y
      change G q (w++Y) = 0
      by_contra hg
      have := ((hs q).nodup hg).length_le_card
      rw [List.length_append] at this
      omega
    rw [hz,map_zero,abs_zero]
    positivity
  choose k hk he using fun q x => dual_source (w := u) (a := r/4)
    (fun i => by unfold u; positivity) (by positivity) B (remainder C (G q) x)
      (fun L hl => h q x L (lift L hl))
  refine ⟨k,hk,fun q x Y => ?_⟩
  have hm := congrFun (he q x) Y
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,B,remainder] at hm
  rw [add_comm,eq_sub_iff_add_eq.mp hm]

end Wick

end Kondo
