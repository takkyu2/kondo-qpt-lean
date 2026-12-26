module

public import Kondo.AxisNear
public import Kondo.AxisMark

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Axis

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d r t : ℝ} {u a z c w : ℂ}


open Readout

theorem one_link (hd : Size L d) (y : Honey L) :
    let x := Readout.links (freeK (honeyJ L) d) (true,0) y
    x ≤ 0.01959 ∧ x^2 ≤ 0.001782*x+addOn y := by
  have hp := (Radial.parameters hd).1.nn (true,0) y
  rcases y with ⟨p,i,j⟩
  cases p
  · have hx : links (freeK (honeyJ L) d) (true,0) (false,i,j) = linkB L d i j := by
      simp [links,linkB]
    dsimp only
    rw [hx]
    change 0 ≤ linkB L d i j at hp
    have h1 := mark_nn 0 1 (false,i,j)
    have h2 := mark_nn 1 (-1) (false,i,j)
    have h3 := mark_nn 2 (-3) (false,i,j)
    rcases ab hd i j with hh|⟨h,hh⟩|⟨h,hh⟩|⟨h,hh⟩
    · exact ⟨hh.trans (by norm_num),basic hp (hh.trans (by norm_num)) _⟩
    all_goals
      refine ⟨by linarith only [hh],?_⟩
      have hl := extra hp hh (by norm_num)
      unfold addOn bonus
      unfold bonus at hl
      linarith only [hl,mark_min h,h1,h2,h3]
  by_cases he : (i,j)=(0,0)
  · rw [he,show ((0,0) : Coil.Grid (L+3))=0 from rfl]
    simp only [links,ite_true]
    exact ⟨by norm_num,basic le_rfl (by norm_num) _⟩
  have hx : links (freeK (honeyJ L) d) (true,0) (true,i,j) = linkA L d i j := by
    rw [links,ite_eq_right (show ((true,0):Honey L) ≠ (true,i,j) from
      fun h => he (congrArg Prod.snd h.symm))]
    rfl
  dsimp only
  rw [hx]
  exact ⟨(aa hd he).trans (by norm_num),basic hp (aa hd he) _⟩

theorem second (hd : Size L d) :
    let K := freeK (honeyJ L) d
    (∑ j, links K (true,0) j ^ 2) ≤ 0.081*Infra.count K^2 := by
  have hh := sum_le_sum (s := univ) fun j _ => (one_link hd j).2
  rw [sum_add_distrib,← Finset.mul_sum,addon_sum,← degree,Radial.degree hd.pos] at hh
  have hl := (Radial.parameters hd).2.2.2.2.2.1
  unfold bonus at hh
  dsimp only
  linarith only [hh,hl,sq_nonneg (Infra.count (freeK (honeyJ L) d)-0.13278)]

end Axis

end Kondo
