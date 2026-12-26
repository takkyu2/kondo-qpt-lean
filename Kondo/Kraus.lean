module

public import Kondo.PolarBlock

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker

namespace Kondo

namespace Choi

variable {D I : Type} [Fintype I]

abbrev Duo (I : Type) := Matrix (I × I) (I × I) ℝ

def Good (F : D → D → Duo I) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (A : D → T → Matrix I I ℝ),
    ∀ a b, F a b = ∑ i, A a i ⊗ₖ A b i

variable {F G : D → D → Duo I}

omit [Fintype I] in
theorem single (A : D → Matrix I I ℝ) : Good (fun a b => A a ⊗ₖ A b) :=
  ⟨Unit,inferInstance,fun a _ => A a,fun _ _ => by simp⟩

omit [Fintype I] in
theorem Good.zero : Good (fun _ _ : D => (0 : Duo I)) :=
  ⟨Empty,inferInstance,fun _ _ => 0,fun _ _ => by simp⟩

omit [Fintype I] in
theorem Good.one [DecidableEq I] : Good (fun _ _ : D => (1 : Duo I)) := by
  simpa only [one_kronecker_one] using single (fun _ : D => (1 : Matrix I I ℝ))

omit [Fintype I] in
theorem Good.add (h : Good F) (k : Good G) : Good (fun a b => F a b + G a b) := by
  obtain ⟨T,t,A,hA⟩ := h
  obtain ⟨S,s,B,hB⟩ := k
  exact ⟨T ⊕ S,inferInstance,fun a => Sum.elim (A a) (B a),
    fun a b => by dsimp only; rw [hA,hB,Fintype.sum_sum_type]; rfl⟩

omit [Fintype I] in
theorem Good.scale (h : Good F) {r : ℝ} (hr : 0 ≤ r) :
    Good (fun a b => r • F a b) := by
  obtain ⟨T,t,A,hA⟩ := h
  refine ⟨T,t,fun a i => Real.sqrt r • A a i,fun a b => ?_⟩
  simp only [hA,Finset.smul_sum,smul_kronecker,kronecker_smul,smul_smul,
    Real.mul_self_sqrt hr]

theorem Good.mul (h : Good F) (k : Good G) : Good (fun a b => F a b * G a b) := by
  obtain ⟨T,t,A,hA⟩ := h
  obtain ⟨S,s,B,hB⟩ := k
  refine ⟨T × S,inferInstance,fun a i => A a i.1 * B a i.2,fun a b => ?_⟩
  dsimp only
  rw [hA,hB,Finset.sum_mul,Fintype.sum_prod_type]
  simp only [Finset.mul_sum,mul_kronecker_mul]

theorem Good.pow [DecidableEq I] (h : Good F) (n : ℕ) : Good (fun a b => F a b ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Good.one (I := I) (D := D))
  | succ n ih => simpa only [pow_succ] using ih.mul h

omit [Fintype I] in
theorem Good.sum {T : Type} {A : T → D → D → Duo I} (s : Finset T)
    (h : ∀ i, Good (A i)) : Good (fun a b => ∑ i ∈ s, A i a b) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Good.zero (I := I) (D := D))
  | @insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih

end Choi

end Kondo
