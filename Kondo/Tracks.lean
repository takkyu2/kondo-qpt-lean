module

public import Kondo.CostGrad
public import Kondo.AllCuts

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

variable {J K : V → V → ℝ} {η f a b : V → ℝ} {σ : W → ℝ} {d : ℝ}

def Tracks (J K : V → V → ℝ) (η : V → ℝ) (i j : V) :=
  J i j ≠ 0 ∧ ∃ (W : Type) (l r : W → V) (σ : W → ℝ),
    Wall J η l r σ ∧ Wall K η l r σ ∧ ∃ k, l k = i ∧ r k = j

theorem Wall.contract (hw : Wall K η l r σ) (hk : ∀ i j, K i j = K j i)
    (hc : duplicate l r f a b) :
    edges K a + edges K b ≤ 2 * edges K f := by
  have ha := hw.no_cross (f := a) (fun k => (hc.1 k).trans (hc.2.1 k).symm)
  have hb := hw.no_cross (f := b) (fun k => (hc.2.2.1 k).trans (hc.2.2.2 k).symm)
  simp only [hw.edge_sum hk,ha,hb,show a ∘ l = f ∘ l from funext hc.1,
    show a ∘ r = f ∘ l from funext hc.2.1,show b ∘ l = f ∘ r from funext hc.2.2.1,
    show b ∘ r = f ∘ r from funext hc.2.2.2]
  have hp : 0 ≤ acrossCost K l r f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hp]

theorem smallField.inherit (hf : smallField f) (ha : a ∈ options f) : smallField a := by
  intro i
  obtain ⟨k,_,hk⟩ := mem_image.mp (available.mp ha i)
  rw [← hk]
  exact hf k

theorem flatten {t : ℝ} (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hk : ∀ i j, K i j = K j i) (hd : 0 < d) (ht : 0 < t) (hf : smallField f) :
    ∃ z ∈ options f, smallField z ∧ value J η d z + t*edges K z ≤ value J η d f + t*edges K f ∧
      ∀ i j, Tracks J K η i j → z i = z j := by
  obtain ⟨z,hz,he,hm⟩ := min_bad (fun v => value J η d v + t * edges K v) (edges J) f
  refine ⟨z,hz,hf.inherit hz,he,?_⟩
  rintro _ _ ⟨h0,W,l,r,σ,hw,hv,k,rfl,rfl⟩
  let _ := Fintype.ofInjective l hw.injL
  obtain ⟨a,b,hc⟩ := clones hw.sides z
  obtain ⟨ha,hb⟩ := children hw.sides hc hz
  by_contra this
  apply (hw.drop hj hc k h0 this).not_ge
  apply hm a ha b hb
  have hc' := reflects hd hj hp W l r σ hw z a b hc
  have hd' := mul_le_mul_of_nonneg_left (hv.contract hk hc) ht.le
  unfold value
  linarith only [hd',hc']

end Mirror

end Kondo
