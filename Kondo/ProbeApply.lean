module

public import Kondo.ProbeCover
public import Kondo.ProbeTrial
public import Kondo.Translations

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

variable {ε μ : ℝ}

/-- Closing the three errors only requires one invocation of the static bound,
with tolerance chosen before the volume and the positions of the probes. -/
theorem local_bound {I : Type} [Fintype I] [Nonempty I] {F : V × V → ℝ}
    (p : Mild o J g u a) (h : Sample J η k U F f)
    (law : FiniteLaw (H o J g u) η) (hw : Ground (H o J g u) ω)
    (hh : Slab.edgesBound o J η g u a μ)
    (π : I → Motion J) (hπ : ∀ i j, (π i).sign j = 1) (hc : ∀ i x, η ((π i).site x) = η x)
    (back : V → V → I) (hb : ∀ i x, back x ((π i).site x) = i)
    (hI : Fintype.card V ≤ 2 * Fintype.card I)
    (ht : 0 < t) (htk : t*k ≤ 1/300) (hu : 0 < μ)
    (hd : μ*density k n + drift t k n ≤ t^2*ε) :
    test (H o J g u) o a ω (Arrows.source J η F) f ≤ rate a * Arrows.cost J F + ε := by
  obtain ⟨s,hs,hm,hN⟩ := cover p h.width n π back hb hI
  exact finish ht hm hu hN hd (copies p h law hw hh ht htk π hπ hc hs)

abbrev Cells (L : ℕ) := ZMod (L+3) × ZMod (L+3)

theorem honey_linear (hg : 0 < g) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1)
    (ha : 0 < a) (hl : a ≤ 1/256) (hk : 0 < k) (he : 0 < ε) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ ω, Ground (H (ordering _) (honeyJ L) g u) ω →
      ∀ U F f, Sample (honeyJ L) honeyColor k U F f →
        test (H (ordering _) (honeyJ L) g u) (ordering _) a ω
          (Arrows.source (honeyJ L) honeyColor F) f ≤ rate a * Arrows.cost (honeyJ L) F + ε := by
  obtain ⟨t,n,μ,ht,hk',hμ,hd⟩ := choose_slack hk he
  obtain ⟨N,hN⟩ := honey_edges _ _ _ _ hg.le hu hb ha hl hμ
  refine ⟨N,?_⟩
  intro L hL ω hw U F f h
  refine local_bound (honey_mild (ordering_injective _) hg.le hu hb ha hl) h
    (honey_finite L _ _ hg hu) hw (hN L hL _ (ordering_injective _))
    (fun x : Cells L => honeySlide (false,x)) (fun _ _ => rfl) ?_
    (fun i j => i.2-j.2) ?_ ?_ ht hk' hμ hd
  · intro i x
    simp [honeyColor,honeySlide,signedBondMotion,centerHoney]
  · intro i x
    simp [honeySlide,signedBondMotion,centerHoney,Prod.ext_iff]
  simp [Cells,Honey]

end Probe

end Kondo
