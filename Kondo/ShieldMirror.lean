module

public import Kondo.ShieldField
public import Kondo.TrailPressure

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

open Mirror
variable {η f b c : V → ℝ} {t ε : ℝ}

open Clifford
variable {W : Type} [Fintype W] {l r : W → V} {σ : W → ℝ}

def price (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u a : ℝ) (f : V → ℝ) :=
  (1/a^2) * edges J f / 4 - press o J g u a (twist J η f)

theorem reflect_price (m : Mild o J g u a) (hp : bipartite J η) (hs : sparse J)
    (hw : Wall J η l r σ) (hd : Mirror.duplicate l r f b c)
    (hf : calm f) (hb : calm b) (hc : calm c) :
    price o J η g u a b + price o J η g u a c ≤ 2*price o J η g u a f := by
  obtain ⟨hl,hr,hb',hc'⟩ := twist_clones hw m.sym (J := J) (fun _ _ _ => rfl) hd
  have hh : 2 * press o J g u a (twist J η f) ≤ (1/a^2) * acrossCost J l r f +
      (press o J g u a (twist J η b) + press o J g u a (twist J η c)) := by
    apply log_compare (transfer_symm _ _ _ _) (transfer_symm _ _ _ _) (transfer_symm _ _ _ _)
      (slab_positive m (hf.twisted hp hs)) (slab_positive m (hb.twisted hp hs))
      (slab_positive m (hc.twisted hp hs))
    intro n hn
    have hd' := slab_reflect hw hp m.inj m.sym g u m.pos hn _ _ _ _ hl hr hb' hc'
    dsimp only at hd'
    rw [bridge_cost hw,show (n:ℝ)/a^2 * acrossCost J l r f =
      n*((1/a^2)*acrossCost J l r f) by ring] at hd'
    exact hd'
  unfold price
  linear_combination hh + ((1/a^2)/4) * split_cost hw m.sym hd

theorem flatten_price (m : Mild o J g u a) (hp : bipartite J η) (hs : sparse J)
    (hk : ∀ i j, K i j = K j i) (ht : 0 < t) (hf : calm f) :
    ∃ z ∈ options f, calm z ∧
      price o J η g u a z + t*edges K z ≤ price o J η g u a f + t*edges K f ∧
      ∀ i j, Tracks J K η i j → z i = z j := by
  obtain ⟨z,hz,he,hm⟩ := min_bad (fun v => price o J η g u a v + t * edges K v) (edges J) f
  refine ⟨z,hz,hf.inherit hz,he,?_⟩
  rintro _ _ ⟨h0,W,l,r,σ,hw,hv,k,rfl,rfl⟩
  let _ := Fintype.ofInjective l hw.injL
  obtain ⟨b,c,hc⟩ := clones hw.sides z
  obtain ⟨hb,hc'⟩ := children hw.sides hc hz
  by_contra this
  apply (hw.drop m.sym hc k h0 this).not_ge
  apply hm b hb c hc'
  have h := reflect_price m hp hs hw hc (hf.inherit hz) (hf.inherit hb) (hf.inherit hc')
  have h' := mul_le_mul_of_nonneg_left (hv.contract hk hc) ht.le
  linarith only [h',h]

end Growth

end Kondo
