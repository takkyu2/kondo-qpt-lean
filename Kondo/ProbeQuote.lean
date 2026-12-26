module

public import Kondo.ProbeLinear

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

open Pulse
variable {s : Finset I} {F : I → V × V → ℝ} {z : I → V → ℝ}
  {L W : I → Finset V} {ε y : ℝ}

/-- Compare the work done by many separated probes against the single extensive slack. -/
theorem many (p : Mild o J g u a) (h : Slab.edgesBound o J η g u a ε)
    (he : ∀ i, Arrows.Skew (F i)) (hs : isolated s F) (ht : 0 ≤ t)
    (hk : ∀ i, ∀ x, |F i x| ≤ k) (htk : t*k ≤ 1/300)
    (hv : ∀ i, ∑ j, |Arrows.source J η (F i) j| ≤ k)
    (hd : ∀ i, Arrows.cost J (F i) = d)
    (hz : ∀ i, ∑ j, |z i j| ≤ k)
    (hu : ∀ i, supported (L i) (z i)) (hL : ∀ i, ((L i).card:ℝ) ≤ k)
    (hW : ∀ i, nearby J n (W i) (Arrows.source J η (F i)))
    (h1 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (L i) (L j) ∧ Disjoint (L i) (W j))
    (hω : State ω) (hw : ω (H o J g u) = minEnergy (H o J g u))
    (hy : ∀ i, test (H o J g u) o a ω (Arrows.source J η (F i)) (z i) = y) :
    s.card * (t^2*y) ≤ rate a * (t^2*s.card*d) + ε*Fintype.card V +
      s.card * (t*(2*(1/2:ℝ)^n*k) + overhead t k (2*k) k (2*(1/2:ℝ)^n*k)) := by
  have hh := total_net p ht (htk.trans (by norm_num)) hz hv hu hL hW h1 hω _
    (priced p h he hs ht hk htk hv hd n)
  simp only [hy,sum_const,nsmul_eq_mul,hw,limit] at hh
  linarith only [hh]

end Probe

end Kondo
