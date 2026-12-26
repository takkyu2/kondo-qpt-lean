module

public import Kondo.ShieldField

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

def Skew (f : V × V → ℝ) := ∀ i j, f (i,j) = -f (j,i)
def Small (f : V × V → ℝ) := ∀ i, |f i| ≤ 1/300
def pool (f : V × V → ℝ) := (options f).filter Skew

omit [Fintype V] in
theorem Skew.zero (hf : Skew f) (i : V) : f (i,i) = 0 := by linarith [hf i i]

theorem start (hf : Skew f) : f ∈ pool f := mem_filter.mpr ⟨initial f,hf⟩

theorem Small.inherit (hf : Small f) (hb : b ∈ pool f) : Small b := by
  intro i
  obtain ⟨k,_,hk⟩ := mem_image.mp (available.mp (mem_filter.mp hb).1 i)
  rw [← hk]
  exact hf k

theorem nested (hb : b ∈ pool f) (hc : c ∈ pool b) : c ∈ pool f := by
  refine mem_filter.mpr ⟨available.mpr fun i => ?_,(mem_filter.mp hc).2⟩
  obtain ⟨k,_,hk⟩ := mem_image.mp (available.mp (mem_filter.mp hc).1 i)
  rw [← hk]
  exact available.mp (mem_filter.mp hb).1 k

def copy (h : Function.Bijective (Sum.elim l r)) (p : W → V) (f : V × V → ℝ)
    (x : V × V) :=
  Mirror.glue h (fun i => Mirror.glue h (fun j => f (p i,p j)) 0)
    (fun i => Mirror.glue h 0 (fun j => f (p i,p j))) x.1 x.2

omit [Fintype V] [Fintype W] in
theorem copy_skew (h : Function.Bijective (Sum.elim l r)) (p : W → V) (hf : Skew f) :
    Skew (copy h p f) := by
  intro i j
  obtain ⟨i,rfl⟩ := h.2 i
  obtain ⟨j,rfl⟩ := h.2 j
  cases i <;> cases j <;> simp [copy] <;> apply hf

omit [Fintype W] in
theorem copy_mem (h : Function.Bijective (Sum.elim l r)) (p : W → V) (hf : Skew f) :
    copy h p f ∈ pool f := by
  refine mem_filter.mpr ⟨available.mpr ?_,copy_skew h p hf⟩
  rintro ⟨x,y⟩
  have hz : (0:ℝ) ∈ weights f := mem_image.mpr ⟨(x,x),mem_univ _,hf.zero x⟩
  obtain ⟨i,rfl⟩ := h.2 x
  obtain ⟨j,rfl⟩ := h.2 y
  cases i <;> cases j <;> simp only [copy,Sum.elim_inl,Sum.elim_inr,glue_left,glue_right,
    Pi.zero_apply] <;> first | exact hz | exact mem_image_of_mem _ (mem_univ _)

end Arrows

end Kondo
