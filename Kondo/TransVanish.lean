module

public import Kondo.Test2

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

namespace Plane

def Slow (f : Pt → ℝ) (u : Pt) : Prop :=
  Tendsto (fun x => f (x + u) - f x) cofinite (𝓝 0)

variable {f F : Pt → ℝ} {u v : Pt} {K A b : ℝ}

theorem translate (u : Pt) : Tendsto (fun x => x+u) cofinite cofinite :=
  (show Function.Injective (fun x => x+u) from fun _ _ => add_right_cancel).tendsto_cofinite

theorem Slow.zero (f : Pt → ℝ) : Slow f 0 := by
  simp only [Slow,add_zero,sub_self,tendsto_const_nhds]

theorem Slow.add (h : Slow f u) (g : Slow f v) : Slow f (u+v) := by
  unfold Slow at *
  simpa only [Function.comp_def,add_assoc,sub_add_sub_cancel,add_zero] using
    (g.comp (translate u)).add h

theorem Slow.neg (h : Slow f u) : Slow f (-u) := by
  unfold Slow at *
  simpa only [Function.comp_def,neg_add_cancel_right,neg_sub,neg_zero] using
    (h.comp (translate (-u))).neg

theorem Slow.smul (h : Slow f u) (k : ℤ) : Slow f (k • u) := by
  induction k using Int.induction_on with
  | zero => rw [zero_smul]; exact Slow.zero f
  | succ _ ih => rw [add_smul,one_smul]; exact ih.add h
  | pred _ ih => rw [sub_smul,one_smul,sub_eq_add_neg]; exact ih.add h.neg

theorem slow_all (h : ∀ a, Slow f (unitStep a)) (u : Pt) : Slow f u := by
  have he : u.1 • unitStep true + u.2 • unitStep false = u := by ext <;> simp [unitStep]
  exact he ▸ ((h true).smul u.1).add ((h false).smul u.2)

theorem slow_avg (h : ∀ a, Slow f (unitStep a)) {R : ℕ} (hR : 0 < R) :
    Tendsto (fun x => smear R f x - f x) cofinite (𝓝 0) := by
  have hh (y z : Pt) : Tendsto (fun x => f (x+y-z) - f x) cofinite (𝓝 0) := by
    simpa only [Slow,← add_sub_assoc] using slow_all h (y-z)
  have ht := avg_limit (f := fun _ => 0) R (fun x y =>
    meanSq R fun z => f (x+y-z) - f x) fun y => by
      simpa only [avg_const hR] using avg_limit (f := fun _ => 0) R
        (fun x z => f (x+y-z) - f x) (hh y)
  simpa only [smear,avg_sub,avg_const hR] using ht

end Plane

end Kondo
