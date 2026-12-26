module

public import Kondo.ShieldField
public import Kondo.Rim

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

variable {m h : ℕ} (hn : n+3 = 4*m+6+h) (d : Axis)

theorem strip_one (x y : Honey n) (hxy : stripK hn d 1 x y ≠ 0) :
    1 ≤ |stripK hn d 1 x y| := by
  obtain ⟨z,rfl⟩ := (chart hn d).surjective x
  obtain ⟨w,rfl⟩ := (chart hn d).surjective y
  cases z <;> cases w <;>
    simp only [stripK,extendK,Equiv.symm_apply_apply,idle,Sum.elim_inl,Sum.elim_inr] at hxy ⊢
    <;> try contradiction
  rename_i x y
  by_cases he : ∃ k, visit x k = y
  · obtain ⟨k,rfl⟩ := he
    rw [netJ,bonds_at _ _ _ (visit_inj _)]
    unfold Mirror.link bar
    split_ifs <;> norm_num
  push Not at he
  exact (hxy (by simp [netJ,bonds,he])).elim

theorem honey_one (x y : Honey n) (hxy : honeyJ n x y ≠ 0) : 1 ≤ |honeyJ n x y| := by
  by_cases he : ∃ k, honeyStep x k = y
  · obtain ⟨k,rfl⟩ := he
    rw [honeyJ,bonds_at _ _ _ (honey_inj _)]
    simp
  push Not at he
  exact (hxy (by simp [honeyJ,bonds,he])).elim

theorem mild_of (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (h1 : ∀ i j, J i j ≠ 0 → 1 ≤ |J i j|) (hs : sparse J)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (hu' : 3*g/4+u/2 ≤ 1) (ha : 0 < a) (ha' : a ≤ 1/256) :
    Mild o J g u a := by
  refine ⟨ho,hj,?_,h1,?_,hg,hu,hu',ha,ha'⟩
  · intro i
    by_contra h
    have he : η i = 0 := by linarith [hp.2 i i h]
    simpa [he] using hp.1 i
  intro i
  refine le_trans (sum_le_sum fun j _ => ?_) (hs i)
  by_cases he : J i j = 0
  · simp [he]
  rw [← sq_abs,pow_two]
  exact le_mul_of_one_le_right (abs_nonneg _) (h1 i j he)

theorem honey_mild {o : Honey n → ℕ} (ho : Function.Injective o)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (hu' : 3*g/4+u/2 ≤ 1) (ha : 0 < a) (ha' : a ≤ 1/256) :
    Mild o (honeyJ n) g u a :=
  mild_of ho honey_symm (honey_bip n) honey_one (fun i => (honey_sq i).le) hg hu hu' ha ha'

theorem strip_mild {o : Honey n → ℕ} (p : Mild o (honeyJ n) g u a) :
    Mild o (stripK hn d 1) g u a :=
  mild_of p.inj (strip_symm hn d 1) (strip_bip hn d 1) (strip_one hn d)
    (strip_sq hn d) p.g0 p.u0 p.onsite p.pos p.small

theorem bad_rows (hh : h ≤ 3) :
    ∃ B : Finset (Honey n), (B.card:ℝ) ≤ 96*((n:ℝ)+3) ∧
      ∀ i ∉ B, ∀ j, stripK hn d 1 i j = honeyJ n i j := by
  let B := univ.filter (fun i => ¬∀ j, stripK hn d 1 i j = honeyJ n i j)
  refine ⟨B,?_,fun i hi => by simpa [B] using hi⟩
  have hr := rim_bound hn d hh (fun i => if i ∈ B then (1:ℝ) else 0)
    (fun i => by split <;> norm_num) (fun x ht => by simp [B,full_row hn d x ht])
  simpa [← sum_filter] using hr

end Growth

end Kondo
