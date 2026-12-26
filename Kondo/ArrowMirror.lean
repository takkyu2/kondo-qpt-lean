module

public import Kondo.ArrowInsert

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Arrows

open Pulse Mirror Growth

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  {g u a t ε : ℝ} {f b c : V × V → ℝ}

theorem reflect (m : Mild o J g u a) (hp : bipartite J η) (hs : sparse J)
    (hw : Wall J η l r σ) (hf : Skew f) (h : Small f) :
    debit o J η g u a (copy hw.sides l f) + debit o J η g u a (copy hw.sides r f)
      ≤ 2*debit o J η g u a f := by
  obtain ⟨hl,hr,hb,hc⟩ := cuts hw m.sym hf
  have hh : 2 * press o J g u a (source J η f) ≤ (1/a^2) * crossing J l r f +
      (press o J g u a (source J η (copy hw.sides l f)) +
      press o J g u a (source J η (copy hw.sides r f))) := by
    apply log_compare (transfer_symm _ _ _ _) (transfer_symm _ _ _ _) (transfer_symm _ _ _ _)
      (slab_positive m (h.faint hp hs))
      (slab_positive m ((h.inherit (copy_mem hw.sides l hf)).faint hp hs))
      (slab_positive m ((h.inherit (copy_mem hw.sides r hf)).faint hp hs))
    intro n hn
    have hd := slab_reflect hw hp m.inj m.sym g u m.pos hn _ _ _ _ hl hr hb hc
    dsimp only at hd
    rw [bridge_sq hw,show (n:ℝ)/a^2 * crossing J l r f =
      n*((1/a^2)*crossing J l r f) by ring] at hd
    exact hd
  unfold debit
  linear_combination hh + ((1/a^2)/4) * cut hw m.sym hf

theorem minimize (m : Mild o J g u a) (hp : bipartite J η) (hs : sparse J)
    (hk : ∀ i j, K i j = K j i) (ht : 0 < t) (hf : Skew f) (h : Small f) :
    ∃ z ∈ pool f, Small z ∧
      debit o J η g u a z + t*cost K z ≤ debit o J η g u a f + t*cost K f ∧
      ∀ i j, Tracks J K η i j → z (i,j) = 0 := by
  let E := fun v => debit o J η g u a v + t*cost K v
  obtain ⟨p,hn,hm⟩ := exists_min_image (pool f) E ⟨f,start hf⟩
  obtain ⟨z,hz,hz'⟩ := exists_min_image ((pool f).filter fun z => E z = E p) (cost J)
    ⟨p,mem_filter.mpr ⟨hn,rfl⟩⟩
  obtain ⟨he,he'⟩ := mem_filter.mp hz
  refine ⟨z,he,h.inherit he,he'.trans_le (hm f (start hf)),?_⟩
  rintro _ _ ⟨h0,W,l,r,σ,hw,hv,k,rfl,rfl⟩
  let _ := Fintype.ofInjective l hw.injL
  have hz0 := (mem_filter.mp he).2
  have ha := nested he (copy_mem hw.sides l hz0)
  have hb := nested he (copy_mem hw.sides r hz0)
  have hr : E (copy hw.sides l z) + E (copy hw.sides r z) ≤ 2 * E z := by
    have hx := reflect m hp hs hw hz0 (h.inherit he)
    have hy := mul_le_mul_of_nonneg_left
      (show cost K (copy hw.sides l z) + cost K (copy hw.sides r z) ≤ 2 * cost K z by
        rw [cut hv hk hz0]
        linarith only [cross_nn K l r z]) ht.le
    unfold E
    linarith only [hx,hy]
  have hi := hz' _ (mem_filter.mpr ⟨ha,by linarith only [hm _ ha,hm _ hb,he',hr]⟩)
  have hj := hz' _ (mem_filter.mpr ⟨hb,by linarith only [hm _ ha,hm _ hb,he',hr]⟩)
  by_contra hne
  linarith only [hi,hj,cut hw m.sym hz0,cross_pos k h0 hne]

end Arrows

end Kondo
