module

public import Kondo.PhysLeg
public import Kondo.BitParity
public import Kondo.BitUnit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold Clifford Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {J : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  (hw : Wall J η l r σ) (hp : bipartite J η)

def twistSign (j : Label V) := mergeSide (labels hw.sides)
    (fun i => sig i.2.2) (fun i => η (l i.1) * σ i.1) j

include hp in
omit [Fintype V] [Fintype W] in
theorem twist_sq (j : Label V) : twistSign hw j * twistSign hw j = 1 := by
  obtain ⟨i,rfl⟩ := (labels hw.sides).2 j
  cases i <;> simp [twistSign,mirror_sign hw hp]

theorem map_l (i : Label W) :
    turnU hw hp * leg (priority hw.sides) (lg l i) =
      twistSign hw (lg l i) • (blockP W * twin (leg (ordering W) i) * turnU hw hp) := by
  rw [twistSign,merge_l,← Matrix.smul_mul]
  apply turn_mult
  intro v
  rw [smul_mulVec,blockP,twin,twin,← mul_kronecker_mul,one_mul,Choi.action,transpose_one,mul_one]
  cases hi : i.2.2 <;>
    simp [leg,lg,hi,sig,reshape,turn_al,turn_cl]

theorem map_r (i : Label W) :
    turnU hw hp * leg (priority hw.sides) (rg r i) =
      twistSign hw (rg r i) • (blockP W * twinR (leg (ordering W) i) * turnU hw hp) := by
  rw [twistSign,merge_r,← Matrix.smul_mul]
  apply turn_mult
  intro v
  rw [smul_mulVec,blockP,twin,twinR,← mul_kronecker_mul,mul_one,one_mul,Choi.action]
  cases hi : i.2.2 <;> simp [leg,rg,hi,reshape,turn_ar,turn_cr]

end Pulse

end Kondo
