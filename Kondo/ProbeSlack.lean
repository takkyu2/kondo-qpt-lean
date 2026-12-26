module

public import Kondo.ProbeQuote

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

variable {ε μ y N M : ℝ}

def density (k : ℝ) (n : ℕ) := 2*(1+(k*(1+4^n))^2)
def drift (t k : ℝ) (n : ℕ) :=
  t*(2*(1/2:ℝ)^n*k) + overhead t k (2*k) k (2*(1/2:ℝ)^n*k)

theorem choose_slack (hk : 0 < k) (he : 0 < ε) :
    ∃ t : ℝ, ∃ n : ℕ, ∃ μ : ℝ, 0 < t ∧ t*k ≤ 1/300 ∧ 0 < μ ∧
      μ*density k n + drift t k n ≤ t^2*ε := by
  let C := 2*(k^3*(2*k)+k^4*k)
  have hc : 0 < C := by unfold C; positivity
  have hl : Tendsto (fun s : ℝ => s^2*C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).pow 2 |>.mul_const C
  have hm : Tendsto (fun s : ℝ => s*k) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).mul_const k
  obtain ⟨t,ht,h1,h2⟩ := (eventually_mem_nhdsWithin.and
    ((hm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/300))).and
    (hl.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))))).exists
  change 0 < t at ht
  have h3 : Tendsto (fun n : ℕ => (1/2:ℝ)^n * (2*k*(t+2*t^2*k))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_const (2*k*(t+2*t^2*k))
  obtain ⟨n,hn⟩ := (h3.eventually (gt_mem_nhds (show 0 < t^2*ε/3 by positivity))).exists
  have hd : 0 < density k n := by unfold density; positivity
  refine ⟨t,n,(t^2*ε/3)/(density k n),ht,h1.le,by positivity,?_⟩
  rw [div_mul_cancel₀ _ hd.ne']
  have hh := mul_le_mul_of_nonneg_left h2.le (sq_nonneg t)
  unfold C at hh
  unfold drift overhead
  linarith only [hh,hn]

theorem finish (ht : 0 < t) (hm : 0 < M) (hu : 0 < μ)
    (hN : N ≤ M*density k n) (hd : μ*density k n + drift t k n ≤ t^2*ε)
    (h : M*(t^2*y) ≤ rate a*(t^2*M*d) + μ*N + M*drift t k n) :
    y ≤ rate a*d + ε := by
  apply le_of_mul_le_mul_left _ (show 0 < M*t^2 by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left hN hu.le,mul_le_mul_of_nonneg_left hd hm.le]

end Probe

end Kondo
