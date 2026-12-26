module

public import Kondo.ProbeDrift
public import Kondo.ProbeSpread

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Probe

open Kondo.Flow Polymer

variable {V I : Type} [Fintype V] {A B C D S X P H' : Op V}
  {a b t d k q : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

open Growth
variable {o : V → ℕ} {J : V → V → ℝ} {η f : V → ℝ} {i j : V}
  {g u δ : ℝ} {n m : ℕ} {R U : Finset V}

variable {F : V × V → ℝ}

structure Sample (J : V → V → ℝ) (η : V → ℝ) (k : ℝ) (U : Finset V)
    (F : V × V → ℝ) (f : V → ℝ) : Prop where
  width : (U.card:ℝ) ≤ k
  skew : Arrows.Skew F
  bound : ∀ x, |F x| ≤ k
  start : ∀ x, F x ≠ 0 → x.1 ∈ U
  mass : ∑ j, |Arrows.source J η F j| ≤ k
  rel : supported U f
  size : ∑ j, |f j| ≤ k

theorem Sample.source (h : Sample J η k U F f) : supported U (Arrows.source J η F) := by
  intro i hi
  have hh (j : V) : F (i,j) = 0 := by by_contra hn; exact hi (h.start _ hn)
  simp [Arrows.source,hh]

variable (π : I → Motion J) {s : Finset I}

theorem apart (hs : spaced (fun i => (enlarged J U n).image
    (π i).site) s) {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    Disjoint (U.image (π i).site) (U.image (π j).site) ∧
      Disjoint (U.image (π i).site) ((enlarged J U n).image (π j).site) := by
  have hl (i : I) : U.image (π i).site ⊆ (enlarged J U n).image (π i).site :=
    image_mono _ subset_union_left
  exact ⟨(hs i hi j hj hne).mono (hl i) (hl j),(hs i hi j hj hne).mono_left (hl i)⟩

theorem alone (h : Sample J η k U F f) (hs : spaced (fun i => (enlarged J U n).image
    (π i).site) s) : isolated s (fun i => pushed (π i) F) := by
  intro x i hi j hj hij
  by_contra! ht
  exact disjoint_left.mp (apart π hs hi hj hij).1
    (push_row (π i) h.start x ht.1) (push_row (π j) h.start x ht.2)

end Probe

end Kondo
