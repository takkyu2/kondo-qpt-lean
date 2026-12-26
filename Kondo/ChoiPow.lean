module

public import Kondo.ChoiTwin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker

namespace Kondo

namespace Choi

variable {D I : Type} [Fintype D] [Fintype I]

variable {F : D → D → Duo I}

omit [Fintype D] in
theorem Good.trace_sq (h : Good F) (a b : D) :
    (trace (F a b))^2 ≤ trace (F a a) * trace (F b b) := by
  obtain ⟨T,t,A,hA⟩ := h
  simp only [hA,trace_sum,trace_kronecker,← sq]
  exact sum_mul_sq_le_sq_mul_sq univ (fun i => trace (A a i)) (fun i => trace (A b i))

omit [Fintype D] in
theorem Good.test (h : Good F) (a : D) (Z : Matrix I I ℝ) :
    0 ≤ trace ((Z ⊗ₖ Z) * F a a) := by
  obtain ⟨T,t,A,hA⟩ := h
  simp only [hA,Finset.mul_sum,← mul_kronecker_mul,trace_sum,trace_kronecker]
  exact sum_nonneg fun i _ => mul_self_nonneg _

omit [Fintype D] in
theorem Good.sig [DecidableEq I] (h : Good F) (a : D) (Z : Matrix I I ℝ) (n : ℕ) :
    0 ≤ trace (((Z ⊗ₖ Z) * F a a)^n) :=
  by
    have hh := (((single (fun _ : D => Z)).mul h).pow n).test a 1
    simpa only [one_kronecker_one,one_mul] using hh

end Choi

end Kondo
