module

public import Kondo.ProbeNumbers
public import Kondo.ProbeScale
public import Kondo.ProbeRegular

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

variable {F : V × V → ℝ} {ε : ℝ}

def box (a k : ℝ) := rate a * (3*k^3) + 2*k^2

def stretch (a k ε : ℝ) := k + box a k / (ε/(2*box a k)) * k

def budget (a k ε : ℝ) := ε/(2*(box a k + ε/(2*box a k)))

theorem square (p : Mild o J g u a) (hs : sparse J) (hk : 0 < k)
    (he : 0 < ε) (hω : State ω) (h : Sample J η k U F f)
    (ht : ∀ G, Sample J η (stretch a k ε) U G f →
      test (H o J g u) o a ω (Arrows.source J η G) f ≤
        rate a * Arrows.cost J G + budget a k ε) :
    ω (Pulse.plane (H o J g u) o a (Arrows.source J η F)*M f)^2 ≤
      rate a * Arrows.cost J F * (a*dirichlet (H o J g u) ω (M f)) + ε := by
  have hr : 0 < rate a := by unfold rate; positivity
  have hc : 0 ≤ Arrows.cost J F := sum_nonneg fun i _ => Arrows.row_nn _ _ _
  have hd : 0 < box a k := by unfold box; positivity
  refine regularize hd he (mul_nonneg hr.le hc) ?_ ?_ ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (h.edge_cost hs) hr.le).trans
      (le_add_of_nonneg_right (by positivity))
  · refine (h.spin_cost p hω).trans ?_
    unfold box
    linarith only [sq_nonneg k,show 0 ≤ rate a * (3*k^3) by positivity]
  · exact (h.couple p hω).trans (le_add_of_nonneg_left (by positivity))
  intro r hl
  have h1 : k ≤ stretch a k ε := le_add_of_nonneg_right (by positivity)
  have h2 : |r| * k ≤ stretch a k ε :=
    (mul_le_mul_of_nonneg_right hl hk.le).trans (le_add_of_nonneg_left hk.le)
  have hh := ht _ (h.scale h1 h2)
  rw [scale_source,scale_test,scale_cost,budget] at hh
  linarith only [hh]

end Probe

end Kondo
