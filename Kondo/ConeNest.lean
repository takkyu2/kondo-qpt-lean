module

public import Kondo.ConeWalk
public import Kondo.ConeSite
public import Kondo.BitNorm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse


variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

theorem base_apart (ho : Function.Injective o) (i : Label V) (j : V) (h : i.1 ≠ j) :
    apart o j (leg o i) := by
  intro p B hb
  have hh {D : Atom} (hd : Graded true D) :
      place o i.1 true D * place o j p B = signBit p • (place o j p B * place o i.1 true D) := by
    simpa only [Bool.true_and] using place_swap o ho h hd hb
  unfold leg
  split
  · change (place o i.1 true (Kondo.lower i.2.1))ᵀ * _ = _ • (_ * (place o i.1 true (Kondo.lower i.2.1))ᵀ)
    rw [place_trans]
    exact hh (lower_odd _).transpose
  exact hh (lower_odd _)

theorem hop_apart (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) {j : V}
    (hx : ∀ k, k = j ∨ J k j ≠ 0 → apart o k X) (g u : ℝ) :
    apart o j (comm (H o J g u) X) := by
  have h := hx j (.inl rfl)
  have hz : apart o j 0 := fun _ _ _ => by simp
  change apart _ _ (comm (kinetic o J + ∑ i, atSite i (vertex g u)) X)
  rw [kinetic_link,show ∀ A B : Op V, comm (A+B) X = comm A X + comm B X from
    fun A B => by simp only [comm,add_mul,mul_add]; abel]
  simp only [comm_sum]
  apply apart.add
  · refine apart.sum fun i => apart.sum fun k => ?_
    by_cases ha : J i k = 0
    · simpa [ha,comm] using hz
    by_cases hn : j ∈ ({i,k} : Finset V)
    · rw [comm_smul,comm_eq.mpr (apart.link_comm (o := o) (X := X) (i := i) (k := k) ?_ ?_),
        smul_zero]
      · exact hz
      · apply hx; simp only [mem_insert,mem_singleton] at hn
        rcases hn with rfl|rfl
        · exact .inl rfl
        exact .inr ha
      apply hx; simp only [mem_insert,mem_singleton] at hn
      rcases hn with rfl|rfl
      · exact .inr (by rwa [hj])
      exact .inl rfl
    exact h.comm ((inside_link ho i k).smul _) hn
  refine apart.sum fun i => ?_
  by_cases hn : i = j
  · subst i
    rwa [comm_eq.mpr (h.site_comm g u)]
  exact h.comm (Inside.site ho (vertex_even _ _) (mem_singleton_self i))
    (by simpa using Ne.symm hn)

theorem nest_apart (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (g u : ℝ) (i : Label V) (j : V) (n : ℕ) (h : (reach J ^ n) i.1 j = 0) :
    apart o j (Slab.nest (H o J g u) n (leg o i)) := by
  induction n generalizing j with
  | zero => exact base_apart ho i j (by simpa [Matrix.one_apply] using h)
  | succ n ih =>
    rw [Slab.nest_outer]
    exact hop_apart ho hj (fun k hk => ih k (reach_prev h hk)) _ _

end Pulse

end Kondo
