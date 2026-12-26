module

public import Kondo.SquareMGF
public import Kondo.SquareTail
public import Kondo.DemandScale

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluctuation

open Kondo.Flow

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {A B : Op V} {g u T h s δ : ℝ} {m : ℕ}

theorem log_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 1+Real.log ((Fintype.card (Cube n):ℝ)+1) ≤
      a*(Fintype.card (Cube n):ℝ) := by
  filter_upwards [surface (show 0 < a/5 by positivity)] with n hn
  have hx : 1 ≤ ((4*n+6:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 4*n+6)
  linarith only [hx,hn,log_price n]

theorem optimize {Y r n k : ℝ} (hr : 1 ≤ r) (hn : 0 < n) (hk : 0 < k)
    (he : r ≤ g^2*k*n) (hg : 0 < g)
    (hw : ∀ s : ℝ, 0 < s → s ≤ g → k*s^2*n ≤ r → s^2*Y ≤ 6*r^2) :
    Y ≤ 6*k*n*r := by
  have hr' : 0 < r := by linarith
  let s := Real.sqrt (r/(k*n))
  have hs : 0 < s := by unfold s; positivity
  have h : s^2*(k*n) = r := by
    rw [show s^2 = _ from Real.sq_sqrt (by positivity : 0 ≤ r/(k*n))]
    field_simp
  have hl : s ≤ g := by
    have hd : s^2 ≤ g^2 := by
      apply le_of_mul_le_mul_right _ (show 0 < k*n by positivity)
      linarith only [h,he]
    nlinarith only [hd,hg,hs]
  have hm := hw s hs hl (by linarith only [h])
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  linarith only [hm,congrArg (fun x => x*r) h]

theorem law_state (law : FiniteLaw A η) (ha : Aᵀ = A) (T : ℝ) (c : Bool) :
    State (gibbs A T c) := by
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  exact L.gibbs_state law T c

theorem Region.state (d : Region g u T) (m : ℕ) (c : Bool) :
    State (gibbs (H (ordering _) (cubeJ m) g u) T c) := by
  obtain ⟨_,_,_,k⟩ := d.calm
  exact law_state (cube_finite m g u k.pos k.nn) (H_trans _ _ _ _ cube_symm) T c

theorem Region.band (d : Region g u T) (m : ℕ)
    (he : 1+Real.log ((Fintype.card (Cube m):ℝ)+1) ≤
      g^2*(1024+g/T)*(Fintype.card (Cube m):ℝ))
    (c : Bool) {f : Cube m → ℝ} (hp : ∀ i, f i*f i = 1) :
    let A := H (ordering _) (cubeJ m) g u
    let n := (Fintype.card (Cube m):ℝ)
    gibbs A T c (M f*M f) ≤ 6*(1024+g/T)*n*(1+Real.log (n+1)) := by
  intro A n
  obtain ⟨σ,δ,hδ,k⟩ := d.calm
  have hg := k.pos
  have ht := k.temp
  have hn : 0 < n := Cubic.volume m
  have hr : 1 ≤ 1+Real.log (n+1) := le_add_of_nonneg_right
    (Real.log_nonneg (by linarith only [hn]))
  have hr' : Real.log (n+1) ≤ 1+Real.log (n+1) := by linarith
  have hf : ∀ i, (-f) i*(-f) i = 1 := by simp [hp]
  have hw := d.state m c
  apply optimize hr hn (by positivity) he hg
  exact fun s hs hl hv => square_mgf hw hr (hat c d hp hs hl hv hr') (hat c d hf hs hl hv hr')

end Fluctuation

end Kondo
