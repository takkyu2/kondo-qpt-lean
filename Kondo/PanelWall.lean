module

public import Kondo.PanelGate
public import Kondo.Wrap

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Mirror

variable {m n : ℕ} {t b : Period m} {x y : Panel m n} {u : ℝ}

theorem net_wall (b : Period m) (hu : 0 ≤ u) :
    Wall (netJ b u) tint (Subtype.val : Subtype (@front m n b) → Panel m n)
      (reverseRow b ∘ Subtype.val) (fun _ => 1) := by
  have ho (i : Subtype (@front m n b)) : ¬front b (reverseRow b i.val) :=
    fun hf => (opposite_out _ _).mp hf i.property
  refine ⟨paired_of_flip _ _ (opposite_invol _) (opposite_out _),fun _ => one_mul _,?_,
    ?_,?_,?_⟩
  · intro i j
    simp [net_commute]
  · intro i j hn
    by_contra hj
    exact hn (Subtype.ext ((opposite_invol b).injective (gate i.property (ho j) hj).1.symm))
  · intro i
    rw [mul_one]
    by_cases hj : netJ b u i.val (reverseRow b i.val) = 0
    · simp [hj]
    exact hu.trans_eq (gate i.property (ho i) hj).2.symm
  intro i
  cases hi : i.val.1 <;> simp [tint,reverseRow,hi]

theorem net_tracks (r : Period m) (q : ZMod (n+3)) :
    Tracks (netJ 0 1) (netJ 0 0) tint (true,r,q) (false,r-1,q) := by
  let x : Panel m n := (true,r,q)
  have hi : front r x := by simp [front,x,inside]
  have hw (u : ℝ) (hu : 0 ≤ u) := (net_wall (n := n) r hu).regauge
    (z := fun x => ribbon r x.2.1) (fun _ => ribbon_sq _ _) (gauge_net r u)
  refine ⟨?_,_,_,_,_,hw 1 zero_le_one,hw 0 le_rfl,⟨x,hi⟩,rfl,?_⟩
  · rw [show (false,r-1,q) = visit x 0 by simp [visit,x,vertical,sub_eq_add_neg]]
    rw [netJ,bonds_at visit _ x (visit_inj x),link]
    simp only [↓reduceIte,one_mul,bar]
    split <;> norm_num
  simp [reverseRow,opposite,invert,x,sub_eq_add_neg,add_comm]

theorem tracks_visit (x : Panel m n) : Tracks (netJ 0 1) (netJ 0 0) tint x (visit x 0) := by
  rcases x with ⟨s,r,q⟩
  cases s
  · have hr := (net_tracks (r+1) q).reverse (net_sym _ _) (net_sym _ _)
    simpa [visit,vertical] using hr
  simpa [visit,vertical,sub_eq_add_neg] using net_tracks r q

end Mirror

end Kondo
