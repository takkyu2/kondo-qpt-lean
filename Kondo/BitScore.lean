module

public import Kondo.BitInter

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {T U I : Type} [Fintype T] [Fintype U] [Fintype I] [DecidableEq I]
  {l r : U → T} (h : Function.Bijective (Sum.elim l r))
variable {D : Type} [Fintype D] [DecidableEq D] {M : Matrix (I × I) D ℝ}
    {K E F L : Duo I} {A B : Matrix D D ℝ} {d w : T → ℝ}
variable {q : U → ℝ} {C : U → Matrix I I ℝ} {Y : T → Matrix D D ℝ}
  {A₁ A₂ : Matrix I I ℝ}

def score (q : U → ℝ) (B : Bool → Matrix I I ℝ) (C : U → Matrix I I ℝ)
    (t : ℝ) (n : ℕ) (w : Bool → Bool → U → ℝ) (a b : Bool) :=
  trace ((read (ordering U) q B C t w a b)^n)

theorem score_bound (q : U → ℝ) (B : Bool → Matrix I I ℝ) (C : U → Matrix I I ℝ)
    (x : U → ℝ) (v : Bool → U → ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    let Z := score q B C t n (covers x (rates t q) v)
    (Z false true)^2 ≤ Real.exp (n * (∑ i, (x i)^2)) * (Z false false * Z true true) :=
  trace_bound (ordering_injective _) q B C x v ht n

include h in
theorem score_trace {o : T → ℕ} (ho : Function.Injective o)
    (hm : Mᵀ * M = 1) (hn : M * Mᵀ = 1) (hk : K*K = 1) (ht : Kᵀ = K)
    (hd : ∀ j, d j * d j = 1)
    (hl : ∀ i, twin (C i) * K = -(K * twin (C i)))
    (hr : ∀ i, twinR (C i) * K = K * twinR (C i))
    (hL : ∀ i, M * Y (l i) = d (l i) • (K * twin (C i) * M))
    (hR : ∀ i, M * Y (r i) = d (r i) • (K * twinR (C i) * M))
    (he : drift A₁ A₁ * K = K * drift A₁ A₁)
    (hf : crossing q C * K = -(K * crossing q C))
    (ha : M * A = (drift A₁ A₁ + crossing q C) * M)
    (w : T → ℝ) (t : ℝ) {n : ℕ} (hn' : n ≠ 0)
    {p : Bool → Bool → U → ℝ} {a b : Bool} (h1 : p a b = w ∘ l) (h2 : p b a = w ∘ r) :
    score q (fun _ => A₁) C t n p a b = trace ((transfer o A Y t w)^n) := by
  simp only [score,read,layer,h1,h2]
  exact unfolded_trace h ho hm hn hk ht hd hl hr hL hR he hf ha w t hn'

end Pulse

end Kondo
