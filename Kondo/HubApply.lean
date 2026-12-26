module

public import Kondo.HubConstants
public import Kondo.HubCriterion
public import Kondo.NoiseTable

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
  {F L : X → X → ℝ} {g dt β u : ℝ} {w : BaseResponse J F L}

variable [Fintype V] {N D : Type} [Fintype N] [Fintype D]

omit [Fintype V] [Fintype X] in
theorem Weak.high (h : Weak g u) {q : Field X → ℕ}
    (b : Noise.Tri D (kernel F) q 1)
    (l : Wick.Factor N (diagonalSpin L) (width 8192 g)) :
    Noise.Gaussian (kernel (F-L)) 4 := by
  rw [show kernel (F-L) = kernel F - kernel L by ext x y; exact (kernel_sub F L x y).symm]
  have he := b.difference l.gram (pairing_skew _)
  have hp := l.pos
  have hl := h.r1
  unfold rad at hl
  intro Y p K hk W
  exact (he hk W).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)

theorem Weak.criterion (h : Weak g u) (k : Range g 8192 dt β)
    (p : Propagators π F L 8192 (band 8192 g) dt β)
    (hj : ∀ x a, |J x a| ≤ dt*g/4)
    (he : ∀ q x, |w.field q x| ≤ dt*g^3)
    (hw : Law (dt*u) w) (hn : Noise.Gaussian (kernel (F-L)) 4) :
    ∃ c, Criterion c π (width 8192 g) (8*width 8192 g) (dt*u) w := by
  have raw := k.raw p
  obtain ⟨K,D,hc,hq⟩ := raw.stable_sq
  have hx (o : Bool) (x y : X) : |orientKernel (F-L) o x y| ≤ guardH F L x y := by
    cases o
    · exact le_add_of_nonneg_right (abs_nonneg _)
    exact le_add_of_nonneg_left (abs_nonneg _)
  have hs (x : X) (i : Dir) : |J x i| ≤ dt*g :=
    (hj x i).trans (by linarith only [raw.jp])
  have hb := k.width_pos
  refine ⟨⟨dt*g,dt*g^3,band 8192 g,guardH F L,K,D⟩,⟨?_,by positivity,by linarith,k.low p⟩⟩
  intro Λ
  apply Ready.sharp _ (h.cost k.step)
  have hf := fun x => h.first k.step (sum_nonneg fun y _ => raw.nn x y) (raw.row x)
  refine ⟨⟨⟨hc,hs,he,hx⟩,hw,hn,h.r1,hj,?_⟩,hf,h.second k.step raw.sq hq⟩
  intro x
  have hl := (hf x).trans (div_le_div_of_nonneg_right
    ((min_le_left _ _).trans h.r1) (by norm_num))
  linarith only [hl]

end Gas.Hub

end Kondo
