module

public import Kondo.GridPerm
public import Kondo.GridCoord
public import Kondo.GridTriangle

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

open Routes
attribute [local irreducible] atoms table cells

def symm16 (F : ℝ → ℝ) (i j l : ℕ) :=
  ((copies i : ℝ) * copies j * copies l) * F (profile (point i j l))

theorem fold_all (F : ℝ → ℝ) :
    ∑ k : Freq 16, F (profile k) = ∑ i ∈ range 9, tri (symm16 F) i := by
  have h₁ (i j l : ℕ) : symm16 F i j l = symm16 F j i l := by
    unfold symm16
    rw [profile_flip i j l]
    ring
  have h₂ (i j l : ℕ) : symm16 F i j l = symm16 F i l j := by
    unfold symm16
    rw [profile_turn i j l]
    ring
  rw [← triangle _ h₁ h₂,← Equiv.sum_comp grid16 (fun k => F (profile k)),
    Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,grid16,Equiv.coe_fn_mk]
  rw [fold16]
  · refine sum_congr rfl fun i _ => ?_
    rw [fold16,Finset.mul_sum]
    · refine sum_congr rfl fun j _ => ?_
      rw [fold16,Finset.mul_sum,Finset.mul_sum]
      · refine sum_congr rfl fun l _ => ?_
        unfold symm16 point
        ring
      · intro l
        simp [profile,shape,cosN_neg]
    · intro j
      simp [profile,shape,cosN_neg]
  · intro i
    simp [profile,shape,cosN_neg]

theorem tri_mono {f g : ℕ → ℕ → ℕ → ℝ} (h : ∀ i j l, f i j l ≤ g i j l) (i : ℕ) :
    tri f i ≤ tri g i := by
  unfold tri
  gcongr with j _ l _
  all_goals exact h _ _ _

end Grid

end Kondo
