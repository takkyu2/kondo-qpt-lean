module

public import Kondo.ShearPair

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology Set NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi

variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype T]

def orient (x : ℝ) (a b : Bool) : ℝ := if a=b then 0 else if a then -x else x

def amp (x : ℝ) (a b : Bool) : ℝ := if a=b then Real.exp (x^2/2) else 1

set_option maxHeartbeats 600000 in
omit [Fintype I] [DecidableEq I] in
theorem band (P : Bool → Matrix I I ℝ) (Q : Matrix I I ℝ) (x : ℝ) :
    Choi.Good (fun a b => amp x a b •
      (((P a+orient x a b • Q) ⊗ₖ (P b-orient x a b • Q)) + Q ⊗ₖ Q)) := by
  let B : Bool → Matrix I I ℝ := fun a => if a then -Q else Q
  let D : Bool → Matrix I I ℝ := fun a => if a then -(P a) else P a
  obtain ⟨hp,hq,h1,h2⟩ := cost x
  have h := ((pair P B hp h1).add (pair (fun _ => Q) D hq h2)).scale
    (show (0:ℝ) ≤ 1/2 by norm_num)
  convert h using 1
  funext a b
  ext ⟨i,j⟩ ⟨k,l⟩
  cases a <;> cases b <;>
    simp [amp,orient,B,D] <;> ring

omit [Fintype I] [DecidableEq I] in
theorem coeff (P : Matrix I I ℝ) (x : ℝ) :
    Choi.Good (fun a b => amp x a b • (P ⊗ₖ P)) := by
  let G : Bool → Bool → Matrix I I ℝ := fun a i => if a=i then P else 0
  have h : Choi.Good (fun a b => ∑ i, G a i ⊗ₖ G b i) := ⟨Bool,inferInstance,G,fun _ _ => rfl⟩
  have ht := (single (fun _ : Bool => P)).add
    (h.scale (sub_nonneg.mpr (Real.one_le_exp (show 0 ≤ x^2/2 by positivity))))
  convert ht using 1
  funext a b
  cases a <;> cases b <;> simp [amp,G,sub_smul]

end Pulse

end Kondo
