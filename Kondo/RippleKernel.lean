module

public import Kondo.RippleRaw
public import Kondo.BridgeScreen
public import Kondo.RipplePin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L : X → X → ℝ} {g u dt β T σ δ a b r h η : ℝ}
  {c : Rates X V} {s : Spins π} {f₀ f : Obs X} {w : BaseResponse J F L}
  {i : V} {z : List X}

variable [Fintype V] {N D : Type} [Fintype N] [Fintype D]

omit [Fintype X] [Fintype V] in
theorem Calm.noise (d : Calm g u T σ δ) {q : Field X → ℕ}
    (b : Noise.Tri D (kernel F) q 1) (l : Wick.Factor N (diagonalSpin L) (8192*σ)) :
    Noise.Gaussian (kernel (F-L)) 4 := by
  rw [show kernel (F-L) = kernel F - kernel L by ext x y; exact (kernel_sub F L x y).symm]
  have he := b.difference l.gram (pairing_skew _)
  have hp := l.pos
  intro Y p K hk W
  exact (he hk W).trans (pow_le_pow_left₀ (by positivity) (by linarith only [d.width]) _)

theorem Calm.criterion (d : Calm g u T σ δ) (hd : 0 < dt)
    (p : Propagators π F L 8192 σ dt (1/T)) (hf : ∀ x, F x x = -(1/2))
    (l : Wick.Factor N (diagonalSpin L) (8192*σ))
    (hj : ∀ x a, |J x a| ≤ dt*g/4) (he : ∀ q x, |w.field q x| ≤ dt*(δ*T/128))
    (hw : Law (dt*u) w) (hn : Noise.Gaussian (kernel (F-L)) 4) :
    ∃ c : Rates X V, c.δ = δ ∧ Criterion c π (8192*σ) (8*(8192*σ)) (dt*u) w := by
  have raw := d.raw hd p
  obtain ⟨K,D,hc⟩ := raw.stable
  have hx (o : Bool) (x y : X) : |orientKernel (F-L) o x y| ≤ guardH F L x y := by
    cases o
    · exact le_add_of_nonneg_right (abs_nonneg _)
    exact le_add_of_nonneg_left (abs_nonneg _)
  have hj' (x : X) (i : Dir) : |J x i| ≤ dt*g :=
    (hj x i).trans (by linarith only [raw.jp])
  have hs := d.spos
  refine ⟨⟨dt*g,dt*(δ*T/128),δ,guardH F L,K,D⟩,rfl,
    ⟨?_,by positivity,by linarith,d.low_norm p⟩⟩
  intro Λ
  rcases d.caseU with rfl|⟨reg,rfl,rfl⟩
  · have hδ := d.dpos
    apply Ready.sharp _ (by change 2000*|dt*0| ≤ 24*(dt*g)*δ
                            rw [mul_zero,abs_zero,mul_zero]
                            exact mul_nonneg (mul_nonneg (by norm_num) raw.jp) hδ.le)
    refine ⟨⟨⟨hc,hj',he,hx⟩,hw,hn,d.width,hj,?_⟩,?_,?_⟩
    · intro x
      norm_num
    · intro x
      simp only [mul_zero,abs_zero,zero_mul]
      exact div_nonneg (le_min raw.rp.le hδ.le) (by norm_num)
    intro x y
    simp only [mul_zero,abs_zero,zero_mul]
    positivity
  have hs' : SmallRows
      (⟨dt*g,dt*(meshToll g*T/128),meshToll g,guardH F L,K,D⟩ : Rates X V) (dt*u) := by
    constructor
    · intro x
      change dt*g*(∑ y, guardH F L x y) ≤ _
      have hr := p.high x
      unfold meshBand at hr
      linarith only [hr]
    change |dt*u| ≤ dt*g/8
    rw [abs_of_nonneg (mul_nonneg hd.le reg.nn)]
    linarith only [mul_le_mul_of_nonneg_left reg.size hd.le]
  obtain ⟨Q,hQ⟩ := make_ladder raw.nn raw.symm raw.jp hs'.row raw.bp raw.sq
    (dt*(meshToll g*T/128)) (meshToll g) K D
  apply Half.sharp _ (reg.budget (dt := dt) hQ hs' (by change dt*g*(8192/dt) = _;field_simp) rfl)
  refine ⟨⟨⟨hc,hj',he,hx⟩,hw,hn,d.width,hj,hs'.interaction raw.nn⟩,?_⟩
  intro x
  have hl : |L x x| ≤ (8192*meshBand g) ^ 2 := by
    simpa only [diagonalSpin,↓reduceIte] using factor_entry l (x,false) (x,false)
  rw [Pi.sub_apply,Pi.sub_apply,hf,show -(-(1/2)-L x x)-1/2 = L x x by ring]
  exact hl.trans (pow_le_pow_left₀ l.pos (by unfold meshRad meshWidth; linarith) _)

end Gas.Hub

end Kondo
