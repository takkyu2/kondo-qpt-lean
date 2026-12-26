module

public import Kondo.TimeUnion

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Pulse Kondo.Flow MeasureTheory

variable {T : Type} [DecidableEq T] {o : T → ℕ} {S R : Finset T} {i : T}
variable {V : Type} [Fintype V] {C D : T → ℝ → Op V} {X : Op V}

def mixedTerm (o : T → ℕ) (C D : T → ℝ → Op V) (S : Finset T) :=
  (ordered o C S 0)ᵀ * ordered o D S 0

theorem pass_even (o : T → ℕ) (hc : ∀ i, Continuous (C i))
    (hd : ∀ i, Continuous (D i))
    (h : ∀ i ∈ S, ∀ s, C i s * Xᵀ = -(Xᵀ * C i s))
    (h' : ∀ i ∈ S, ∀ s, D i s * X = -(X * D i s)) :
    mixedTerm o C D S * X = X * mixedTerm o C D S := by
  have h1 := ordered_grade (X := Xᵀ) (r := -1) o hc S
    (fun i hi x => by rw [h i hi,neg_one_smul]) 0
  have h2 := ordered_grade (X := X) (r := -1) o hd S
    (fun i hi x => by rw [h' i hi,neg_one_smul]) 0
  have hh := congrArg Matrix.transpose h1
  simp only [transpose_mul,transpose_transpose,transpose_smul] at hh
  rw [mixedTerm,mul_assoc,h2,mul_smul_comm,← mul_assoc,← smul_mul_assoc,← hh,mul_assoc]

def Separate (C D : T → ℝ → Op V) (S R : Finset T) :=
  ∀ i ∈ S, ∀ j ∈ R, ∀ x y, C i x * D j y = -(D j y * C i x)

theorem mixed_split (ho : Function.Injective o)
    (hc : ∀ i, Continuous (C i)) (hd : ∀ i, Continuous (D i))
    (h : Disjoint S R) (hC : Separate C C S R) (hD : Separate D D S R)
    (h' : ∀ i ∈ S, ∀ j ∈ R, ∀ x y, D i x * (C j y)ᵀ = -((C j y)ᵀ * D i x)) :
    mixedTerm o C D (S ∪ R) = mixedTerm o C D S * mixedTerm o C D R := by
  have he : ∀ j ∈ R, ∀ y, C j y * (mixedTerm o C D S)ᵀ =
      (1:ℝ) • ((mixedTerm o C D S)ᵀ * C j y) := by
    intro j hj y
    have ht := congrArg Matrix.transpose (pass_even (X := (C j y)ᵀ) o hc hd
      (S := S) (fun i hi x => by rw [transpose_transpose,hC i hi j hj]) (fun i hi x =>
        h' i hi j hj x y))
    simpa [transpose_mul] using ht
  have hg := congrArg Matrix.transpose (ordered_grade o hc R he 0)
  simp only [transpose_mul,transpose_transpose,one_pow,one_smul] at hg
  rw [mixedTerm,ordered_union ho hc S R h hC,ordered_union ho hd S R h hD,
    transpose_smul,transpose_mul,smul_mul_assoc,mul_smul_comm,smul_smul,cross_cancel,one_smul]
  rw [mul_assoc,← mul_assoc (ordered o C S 0)ᵀ,← mixedTerm,← mul_assoc,← hg,mul_assoc]
  rfl

end Polymer

end Kondo
