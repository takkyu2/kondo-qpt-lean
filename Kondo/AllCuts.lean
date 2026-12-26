module

public import Kondo.FoldMin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

variable {J K : V → V → ℝ} {η f a b : V → ℝ} {σ : W → ℝ} {d : ℝ}

omit [Fintype V] [Fintype W] in
include h in
theorem clones (f : V → ℝ) : ∃ a b : V → ℝ, duplicate l r f a b := by
  refine ⟨glue h (f ∘ l) (f ∘ l), glue h (f ∘ r) (f ∘ r),?_⟩
  simp [duplicate]

def Reflects (J : V → V → ℝ) (η : V → ℝ) (E : (V → ℝ) → ℝ) :=
  ∀ (W : Type) (l r : W → V) (σ : W → ℝ), Wall J η l r σ →
    ∀ f a b : V → ℝ, duplicate l r f a b → E a + E b ≤ 2*E f

def CanCut (J : V → V → ℝ) (η : V → ℝ) (i j : V) :=
  ∃ (W : Type) (l r : W → V) (σ : W → ℝ), Wall J η l r σ ∧ ∃ k, l k = i ∧ r k = j

omit [Fintype V] [Fintype W] in
theorem Wall.injL (hw : Wall J η l r σ) : Function.Injective l := by
  intro i j hij
  exact Sum.inl.inj (@hw.sides.1 (.inl i) (.inl j) hij)

theorem minimize {E : (V → ℝ) → ℝ} (hj : ∀ i j, J i j = J j i)
    (hr : Reflects J η E) (f : V → ℝ) :
    ∃ z ∈ options f, E z ≤ E f ∧ ∀ i j, J i j ≠ 0 → CanCut J η i j → z i = z j := by
  obtain ⟨z,hz,he,hd⟩ := min_bad E (edges J) f
  refine ⟨z,hz,he,?_⟩
  rintro _ _ h0 ⟨W,l,r,σ,hw,k,rfl,rfl⟩
  let _ := Fintype.ofInjective l hw.injL
  obtain ⟨a,b,hc⟩ := clones hw.sides z
  obtain ⟨ha,hb⟩ := children hw.sides hc hz
  by_contra this
  exact (hw.drop hj hc k h0 this).not_ge (hd a ha b hb (hr W l r σ hw z a b hc))

theorem reflects (hd : 0 < d) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η) :
    Reflects J η (fun f => minEnergy (bentSpin (freeK J d) η f)) := by
  intro W l r σ hw f a b hc
  let _ := Fintype.ofInjective l hw.injL
  exact energy hw.sides (reflect hw.sides hd hj hp hw.sign hw.inside hw.match' hw.cut)
    hw.color hc

def Dominated (K : V → V → ℝ) (η : V → ℝ) :=
  ∀ f : V → ℝ, minEnergy (rkky K η) ≤ minEnergy (bentSpin K η f)

theorem dominate [Nonempty V] (hd : 0 < d) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hn : ∀ i j, Relation.ReflTransGen (fun x y => J x y ≠ 0) i j)
    (hall : ∀ i j, J i j ≠ 0 → CanCut J η i j) :
    Dominated (freeK J d) η := by
  intro f
  obtain ⟨z,_,he,hz⟩ := minimize hj (reflects hd hj hp) f
  obtain ⟨x⟩ := ‹Nonempty V›
  have hu (y : V) : z y = z x := by
    induction hn x y with
    | refl => rfl
    | @tail a b _ hed ih => exact (hz a b hed (hall _ _ hed)).symm.trans ih
  rwa [show z = fun _ => z x from funext hu,bentSpin_const] at he

end Mirror

end Kondo
