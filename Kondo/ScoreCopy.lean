module

public import Kondo.BoxSum

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

variable {J K : V → V → ℝ} {F G H' : V → Op V} {A B : W → Op W}
  {u v w : Config V → ℝ}

theorem copied (hk : RefKernel l r K) (hf : Mapped h F A B)
    (hu : Polar (mirrorMap h v) (mirrorMap h u) (mirrorMap h w)) (hb : usual B) :
    v ⬝ᵥ score K F *ᵥ v =
      direct (fun i j => K (l i) (l j)) A (mirrorMap h u) +
      direct (fun i j => K (l i) (l j)) B (mirrorMap h w) +
      2 * bridge (fun i j => K (l i) (r j)) A B (mirrorMap h v) := by
  rw [split_score h hk]
  simp only [← maps_pair h,(hf v _).1,(hf v _).2,hu.copyL,hu.copyR,hb.rhs,direct,bridge]

theorem Polar.self {I : Type} [Fintype I] {P : Matrix I I ℝ} (hp : P.PosSemidef) :
    Polar P P P := by
  refine ⟨hp,hp,?_,?_⟩ <;> rw [Fold.real_pos_trans hp]

def Copies (v u w : Config V → ℝ) :=
  Polar (mirrorMap h v) (mirrorMap h u) (mirrorMap h w)

theorem make_copies (v : Config V → ℝ) :
    ∃ u w, Copies h v u w ∧ u ⬝ᵥ u = v ⬝ᵥ v ∧ w ⬝ᵥ w = v ⬝ᵥ v := by
  obtain ⟨P,Q,hp⟩ := polar_exists (mirrorMap h v)
  obtain ⟨u,rfl⟩ := (mirrorMap h).surjective P
  obtain ⟨w,rfl⟩ := (mirrorMap h).surjective Q
  exact ⟨u,w,hp,by simpa only [maps_pair] using hp.norms⟩

theorem score_copy (hc : Copies h v u w) (hk : RefKernel l r K)
    (hf : Mapped h F A B) (hg : Mapped h G A A) (hh : Mapped h H' B B)
    (ha : usual A) (hb : usual B) :
    2 * (v ⬝ᵥ score K F *ᵥ v) ≤ u ⬝ᵥ score K G *ᵥ u + w ⬝ᵥ score K H' *ᵥ w := by
  unfold Copies at hc
  rw [copied h hk hf hc hb,copied h hk hg (Polar.self hc.left) ha,
      copied h hk hh (Polar.self hc.right) hb]
  linarith only [hc.connect hk.pos A B]

end Mirror

end Kondo
