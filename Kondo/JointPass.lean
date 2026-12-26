module

public import Kondo.JointMinimum
public import Kondo.JointBasis

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Joint

open Real Diffusion Infra Trinomial

variable {V : Type} [Fintype V] [DecidableEq V]
  {K U : V → V → ℝ} {T : Matrix V V ℝ} {e τ η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {m : ℕ} {A D C c I b g q a u v r ε : ℝ}

omit [DecidableEq V] in
theorem elapsed_eq [Nonempty V] (h : Regular K (value K)) (hg : 0 < g)
    (hd : 0 < Infra.count K) (hc : 0 ≤ moment K η ω) (a : ℝ) :
    elapsed K η ω g a = slope (value K) (Infra.count K) (moment K η ω) g a := by
  have hl := sub_nonneg.mpr (count_le h)
  have hn : 0 ≤ exchangeErrorScale g := by unfold exchangeErrorScale; positivity
  have he : speed K η ω g =
      (value K-Infra.count K)/4+Infra.count K*moment K η ω+0.02606*exchangeErrorScale g := by
    rw [speed,moment,mul_div_cancel₀ _ hd.ne']
  rw [elapsed,he,max_eq_right (by positivity)]
  rfl

theorem pass [Nonempty V] (h : Regular K (value K)) (hg : 0 < g) (ha : 0 < a)
    (hd : 0 < Infra.count K) (hc : 0 < c) (hC : c ≤ moment K η ω)
    (hb : 0 ≤ b) (hm : 1 < m) (hq : 0 < q) (hε : 0 < ε)
    (hw : State ω) (hp : ∀ i, η i*η i=1) (he : Bands K T U e τ)
    (hr : 0 ≤ r) (ht : ∀ i, low q (e i/Infra.count K) ≤ (1-e i/value K)^2*τ i^m+r)
    (h1 : moment K η ω - √(moment K η ω)*Infra.charge e (Infra.count K) q -
      (0.05328*exchangeErrorScale g+ε)/(q*Infra.count K) ≤ bottom U e η ω (Infra.count K) q)
    (h2 : value K*(corr T K η ω m-b) ≤
      elapsed K η ω g a * Diffusion.remainder m + 2*penalty g a + a/32 + ε) :
    c-√c*Infra.charge e (Infra.count K) q-(0.05328*exchangeErrorScale g+ε)/(q*Infra.count K)-r/4-
      (slope (value K) (Infra.count K) c g a * rem m+2*penalty g a+a/32+ε)/value K ≤ b := by
  rw [elapsed_eq h hg hd (hc.le.trans hC)] at h2
  apply reduce hg ha hd (count_le h) hc hC hb hr hq hε hm _ h2
  refine h1.trans (loss h he hw hp (by positivity) (fun i => max_le hr ?_))
  linarith only [ht i]

end Joint

end Kondo
