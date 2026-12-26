module

public import Kondo.Pinch

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix NNReal
open MeasureTheory ProbabilityTheory Real

namespace Kondo

namespace Readout

variable {I T : Type} [Fintype I] [Fintype T]

variable {A : Matrix I I ℝ} {q : I → (T → ℝ) → ℝ} {c : T → ℝ}

omit [Fintype T] in
theorem process [DecidableEq I] (a : T → I → ℝ) (hq : Quad q c)
    (hp : ∀ y, (A + diagonal (fun i => q i y)).PosSemidef)
    (S : Finset T) (y : T → ℝ) :
    (wash a S A + diagonal (fun i => q i (shifted a S i y) + ∑ k ∈ S, c k)).PosSemidef := by
  induction S using Finset.induction_on generalizing y with
  | empty =>
    have hw : wash a ∅ A = A := by ext; simp [wash_entry]
    have he (i : I) : shifted a ∅ i y = y := by funext j; simp [shifted]
    simpa [hw,he] using hp y
  | @insert k S hk ih =>
    let Q := fun i t => q i (Function.update (shifted a S i y) k t) + ∑ j ∈ S, c j
    have ht (t : ℝ) : (wash a S A + diagonal (fun i => Q i t)).PosSemidef := by
      simpa only [Q,mix_coord a S _ k y t hk] using ih (Function.update y k t)
    have hv (i : I) : ∃ b d, ∀ t, Q i t = b+d*t+c k*t^2 := by
      obtain ⟨b,d,hb⟩ := hq i (shifted a S i y) k
      refine ⟨b+∑ j ∈ S, c j,d,fun t => ?_⟩
      dsimp only [Q]
      rw [hb]
      abel
    rw [wash_next a hk]
    convert average (a k) hv ht using 2
    congr 1
    funext i
    simp only [Q,mix_add,sum_insert hk]
    abel

theorem full [DecidableEq I] (a : T → I → ℝ) (hq : Quad q c)
    (hp : ∀ y, (A + diagonal (fun i => q i y)).PosSemidef) :
    (wash a univ A + diagonal (fun i => q i (fun k => a k i) + ∑ k, c k)).PosSemidef := by
  have he (i : I) : shifted a univ i 0 = fun k => a k i := by funext j; simp [shifted]
  simpa [he] using process a hq hp univ 0

end Readout

end Kondo
