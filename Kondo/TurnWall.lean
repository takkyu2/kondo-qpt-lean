module

public import Kondo.Rebate
public import Kondo.CubeReflect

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
theorem Wall.reverse (hw : Wall J η l r σ) (hj : ∀ i j, J i j = J j i) :
    Wall J η r l (-σ) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have hh : Sum.elim r l = Sum.elim l r ∘ (Equiv.sumComm W W) := by
      funext i
      cases i <;> rfl
    rw [hh]
    exact hw.sides.comp (Equiv.sumComm W W).bijective
  · intro i
    simp [hw.sign]
  · intro i j
    rw [hw.inside,Pi.neg_apply,Pi.neg_apply,neg_mul_neg,mul_assoc,
      mul_mul_mul_comm (σ i),hw.sign,hw.sign,one_mul,mul_one]
  · intro i j hn
    rw [hj,hw.match' _ _ (Ne.symm hn)]
  · intro i
    rw [hw.color,Pi.neg_apply,neg_mul_neg,hj]
    exact hw.cut i
  intro i
  rw [hw.color,neg_neg]

omit [Fintype V] in
theorem Tracks.reverse {i j : V} (h : Tracks J K η i j) (hj : ∀ i j, J i j = J j i)
    (hk : ∀ i j, K i j = K j i) : Tracks J K η j i := by
  obtain ⟨h0,W,l,r,σ,hw,hv,k,rfl,rfl⟩ := h
  exact ⟨by rwa [hj],W,r,l,-σ,hw.reverse hj,hv.reverse hk,k,rfl,rfl⟩

omit [Fintype V] [Fintype W] in
theorem Wall.regauge (hw : Wall J η l r (fun _ => 1))
    {z : V → ℝ} (hz : ∀ x, z x*z x = 1)
    (hg : ∀ x y, K x y = J x y * (z x * z y)) :
    Wall K η l r (fun i => z (l i) * z (r i)) := by
  refine ⟨hw.sides,?_,?_,?_,?_,hw.color⟩
  · intro i
    rw [mul_mul_mul_comm,hz,hz,one_mul]
  · intro i j
    have hh : z (l i) * z (l j) * (z (l i) * z (r i) * (z (l j) * z (r j))) =
        z (r i) * z (r j) := by
      calc
        _ = (z (l i)*z (l i)) * (z (l j)*z (l j)) * (z (r i)*z (r j)) := by ring
        _ = _ := by rw [hz,hz,one_mul,one_mul]
    rw [hg,hg,hw.inside,one_mul,mul_one,mul_assoc (J (l i) _),hh]
  · intro i j hij
    rw [hg,hw.match' i j hij,zero_mul]
  intro i
  rw [hg,mul_mul_mul_comm, mul_mul_mul_comm (z (l i)),hz,hz,one_mul,mul_one]
  simpa using hw.cut i

end Mirror

end Kondo
