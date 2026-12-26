module

public import Kondo.ProbeBatch

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

variable {V : Type} [Fintype V]

def Slab.localMixed (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (A : Op V)
    (a k ε : ℝ) (ω : Op V →ₗ[ℝ] ℝ) : Prop :=
  ∀ (U : Finset V) (F : V × V → ℝ) (f : V → ℝ),
    let v := fun i => η i * ∑ j, J i j ^ 2 * F (i,j)
    let Y := ∑ i, v i • Slab.slab A o a i
    (U.card:ℝ) ≤ k → (∀ i j, F (i,j) = -F (j,i)) → (∀ x, |F x| ≤ k) →
    (∀ x, F x ≠ 0 → x.1 ∈ U) → (∑ i, |v i|) ≤ k → (∀ i ∉ U, f i = 0) → (∑ i, |f i|) ≤ k →
    ω (Y*M f)^2 ≤ (1/(((4:ℕ):ℝ)*a^2)+((48:ℕ):ℝ)) *
      (∑ i, ∑ j, (J i j*F (i,j))^2) * (a*dirichlet A ω (M f)) + ε

namespace Probe

open Kondo.Flow Polymer

variable {I : Type} {A B C D S X P H' : Op V}
  {a b t d k q : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

open Growth
variable {o : V → ℕ} {J : V → V → ℝ} {η f : V → ℝ} {i j : V}
  {g u δ : ℝ} {n m : ℕ} {R U : Finset V}

theorem local_iff {ε : ℝ} :
    Slab.localMixed o J η A a k ε ω ↔
      ∀ U F f, Sample J η k U F f →
        ω (Pulse.plane A o a (Arrows.source J η F)*M f)^2 ≤
          rate a * Arrows.cost J F * (a*dirichlet A ω (M f)) + ε := by
  simp only [Slab.localMixed,Nat.cast_ofNat]
  constructor
  · exact fun h U F f s => h U F f s.width s.skew s.bound s.start s.mass s.rel s.size
  exact fun h U F f hw hs hb hj hm hr hz => h U F f ⟨hw,hs,hb,hj,hm,hr,hz⟩

end Probe

end Kondo
