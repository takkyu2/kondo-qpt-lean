module

public import Kondo.SpringBuy
public import Kondo.SpringGap
public import Kondo.RadialData

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Spring

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


open Diffusion
variable {L : ℕ} {t d : ℝ} {U : Honey L → Honey L → ℝ} {e τ : Honey L → ℝ}

theorem middle (hd : Size L d) (k : Point L) (a : Bool → ℂ) (ht : 1/20000 ≤ t)
    (hl : t ≤ 0.4) (hv : 400000000000 < L+3) (he : 9-‖honeyF k‖^2=9*t^2) :
    0.996*pref (1.088*t)*((reserve t/t)*Bloch.mass a*(1.5*t^2)) ≤
      π*energy (freeK (honeyJ L) d) a k := by
  obtain ⟨u,v,hu,hv',hx,hy,hb,_⟩ := Radial.pick k
  rw [he] at hb
  have he' : 9-‖1+u^2+v^2‖^2=9*t^2 := by rw [hx,hy]; exact he
  have ht' : 0 < t := by linarith
  obtain ⟨hs,hx'⟩ := narrow ht'.le hl hu hv' he' hb
  have hr := (mass_bound ht'.le hl).1
  obtain ⟨hf,hg⟩ := buy ht hl le_rfl hv
  exact full hu hv' hx hy (by positivity) hs hd.pos hd.cap hv le_rfl a ht' hl he' hx'
    (by positivity) hf hg

theorem dispersion (hd : Size L d) (hv : 400000000000 < L+3)
    (he : Joint.Bands (freeK (honeyJ L) d) (Trinomial.walk L) U e τ)
    (i : Honey L) (ht' : 1-τ i=t^2) (ht : 1/20000 ≤ t) (hl : t ≤ 0.4) :
    slope t*t ≤ e i/Infra.count (freeK (honeyJ L) d) := by
  obtain ⟨hr,_,_,_,_,hD,hD'⟩ := Radial.parameters hd
  obtain ⟨j,a,ha,hj,hp⟩ := Bloch.select hr (free_invariant L hd.pos) he i
  apply charge ht hl (by linarith only [hD]) hD' ha
  rw [← hp]
  exact middle hd j a ht hl hv (by linarith only [hj,ht'])

end Spring

end Kondo
