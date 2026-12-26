module

public import Kondo.RouteDecay
public import Kondo.RouteError
public import Kondo.RouteProject

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

variable {h : ℕ → Z → ℝ} {t z : Z} {u : ℂ →ₗ[ℝ] ℝ}

theorem small (hs : 0 < s) (m : ℕ) (t z : Z) (hu : ∀ w, |u w| ≤ ‖w‖) :
    |amp s t u m z| ≤ 2 := by
  have h1 := (amp_le t z hs m hu).trans (CWalk.pole_le _ hs)
  rw [abs_le]
  constructor <;> nlinarith

theorem estimate (hs : 0 < s) (hq : 0 ≤ q) (hq' : q ≤ 1) (hh : Evolves q h)
    (hu : ∀ w, |u w| ≤ ‖w‖) (he : ∀ y, Inside m y →
      (s^2+(6+q))*amp s t u m y = h 0 y + stepOp q (amp s t u m) y)
    (hn : n+r ≤ m) (hn' : 1 ≤ n) (hz : Inside r z) (hp : ∀ j, 0 ≤ h j z) (hl : l ≤ n) :
    portion s q h l z ^ 2 ≤ 16 ∧
    portion s q h l z ^ 2 ≤ CWalk.pole (loc m t z) s + (84/n)/s^2 := by
  have he' := remainder hq hh (fun z => small hs m t z hu) he hn hz
  have h1 : portion s q h l z ≤ portion s q h n z :=
    sum_le_sum_of_subset_of_nonneg (range_mono hl) fun i _ _ => div_nonneg (hp i) (by positivity)
  have h2 : 0 ≤ portion s q h l z := sum_nonneg fun i _ => div_nonneg (hp i) (by positivity)
  let a := CWalk.baseAt (6+q) s ^ n
  have ha := CWalk.baseAt_bound (show 0 < 6+q by positivity) s
  have ht : a ≤ 1 := pow_le_one₀ ha.1.le ha.2
  have hm := abs_le.mp (small hs m t z hu)
  have hv : portion s q h l z ≤ amp s t u m z + 2*a := by linarith only [h1,(abs_le.mp he').1]
  have hx : portion s q h l z ≤ 4 := by linarith only [hv,ht,hm.2]
  have hd : a ≤ 7/n/s^2 := (geo_decay (by positivity) hs hn').trans
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity))
      (sq_nonneg _))
  refine ⟨by nlinarith,?_⟩
  have h3 := pow_le_pow_left₀ h2 hv 2
  have ha' : 0 ≤ a := pow_nonneg ha.1.le _
  rw [show 84/(n:ℝ)/s^2 = 12*(7/n/s^2) by ring]
  linarith only [h3,amp_le t z hs m hu,mul_le_mul_of_nonneg_right ht ha',
    mul_le_mul_of_nonneg_right hm.2 ha',hd]

end Routes

end Kondo
