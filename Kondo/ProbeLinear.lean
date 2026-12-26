module

public import Kondo.ProbeSum
public import Kondo.ProbeJoint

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
variable {s : Finset I} {F : I → V × V → ℝ} {v : I → V → ℝ}
  {ε : ℝ}

def rate (a : ℝ) := 1/(4*a^2)+48

def limit (a t δ ε E q N M : ℝ) :=
  rate a * (t^2*M*q) + ε*N + M*(t*δ) - a*E

theorem discard (p : Mild o J g u a) (hv : ∀ i, ∑ j, |v i j| ≤ q)
    (ht : 0 ≤ t) (s : Finset I) (w : I → Bool) (n : ℕ) :
    let A := H o J g u
    Cap (signed (fun i => t • approx A o a n (v i)) s w -
      signed (fun i => t • plane A o a (v i)) s w)
      (s.card * (t*(2*(1/2:ℝ)^n*q))) := by
  have hh := Cap.sum s fun i _ => ((approx_tail p (hv i) n).scale t).scale (sign (w i))
  simpa only [signed,smul_sub,sum_sub_distrib,sign_abs,one_mul,abs_of_nonneg ht,
    sum_const,nsmul_eq_mul] using hh

theorem priced (p : Mild o J g u a) (h : Slab.edgesBound o J η g u a ε)
    (he : ∀ i, Arrows.Skew (F i)) (hs : isolated s F) (ht : 0 ≤ t)
    (hk : ∀ i, ∀ x, |F i x| ≤ k) (htk : t*k ≤ 1/300)
    (hv : ∀ i, ∑ j, |Arrows.source J η (F i) j| ≤ q)
    (hd : ∀ i, Arrows.cost J (F i) = d) (n : ℕ) (w : I → Bool) :
    let A := H o J g u
    Below (signed (fun i => t • approx A o a n (Arrows.source J η (F i))) s w)
      (limit a t (2*(1/2:ℝ)^n*q) ε (minEnergy A) d (Fintype.card V) s.card • 1 + a • A) := by
  simp only [Slab.edgesBound,Nat.cast_ofNat] at h
  dsimp only
  apply below_of_states
  intro ω hω
  have hu := h _ (skew_sum he w t) (small_sum hs w ht hk htk) ω hω
  change ω (plane _ _ _ (Arrows.source J η (combined F s w t))) ≤
    rate a * Arrows.cost J (combined F s w t) + _ + _ at hu
  rw [inserted,combined_cost hs] at hu
  simp only [hd,sum_const,nsmul_eq_mul] at hu
  have hl := (discard p hv ht s w n).mean hω
  rw [map_sub] at hl
  rw [limit,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hω.1,mul_one]
  linarith only [hu,(abs_le.mp hl).2]

end Probe

end Kondo
