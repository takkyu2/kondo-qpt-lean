module

public import Kondo.Multiplet

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V D : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {next : V → D → V} {x q r : ℝ} {w : Pattern V → ℝ} {C : Table V}

theorem incident_total (w : Pattern V → ℝ) (C : Table V) :
    ∑ i, incident w C i = 4/3 * mass w C := by
  unfold incident mass
  rw [sum_comm,Finset.mul_sum]
  exact sum_congr rfl fun I _ => by
    rw [← Finset.sum_mul,amount,show (∑ i, units (I i)) = 4/3 * cost I by
      simp only [units,← Finset.mul_sum,fee_sum]]
    ring

theorem shared_split (w : Pattern V → ℝ) (C : Table V) (i j : V) :
    shared w C i j + singleEnd w C i j = incident w C i := by
  rw [add_comm]
  exact sum_filter_add_sum_filter_not univ (fun I : Pattern V => I j = 0)
    (fun I => units (I i) * amount w C I)

theorem shared_nn (hw : Factor w) (C : Table V) (i j : V) :
    0 ≤ shared w C i j :=
  sum_nonneg fun _ _ => mul_nonneg (units_nn _) (amount_nn hw _ _)

theorem single_nn (hw : Factor w) (C : Table V) (i j : V) :
    0 ≤ singleEnd w C i j :=
  sum_nonneg fun _ _ => mul_nonneg (units_nn _) (amount_nn hw _ _)

theorem node_le (hw : Factor w) (C : Table V) (i : V) : node w C i ≤ incident w C i := by
  calc
    _ ≤ ∑ I ∈ hits i univ, units (I i) * amount w C I := sum_le_sum fun I hi =>
      le_mul_of_one_le_left (amount_nn hw _ _) (units_ge (mem_filter.mp hi).2)
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (units_nn _) (amount_nn hw _ _)

theorem incident_move (ho : Function.Injective o) (h : Invariant o J C) (f : Motion J) (i : V) :
    incident (weight x q) C (f.site i) = incident (weight x q) C i := by
  unfold incident
  rw [← Equiv.sum_comp (move f.site)
    (fun I => units (I (f.site i)) * amount (weight x q) C I)]
  simp only [move_at,amount_move ho h]

theorem shared_move (ho : Function.Injective o) (h : Invariant o J C) (f : Motion J) (i j : V) :
    shared (weight x q) C (f.site i) (f.site j) = shared (weight x q) C i j := by
  simp only [shared,hits,Finset.sum_filter]
  rw [← Equiv.sum_comp (move f.site) (fun I =>
    if I (f.site j) ≠ 0 then units (I (f.site i)) * amount (weight x q) C I else 0)]
  simp only [move_at,amount_move ho h]

theorem Shell.edge_const (graph : Shell J next) (ho : Function.Injective o)
    (h : Invariant o J C) {i j k l : V} (hij : J i j ≠ 0) (hkl : J k l ≠ 0) :
    shared (weight x q) C i j = shared (weight x q) C k l := by
  obtain ⟨a,rfl⟩ := graph.cover i j hij
  obtain ⟨b,rfl⟩ := graph.cover k l hkl
  obtain ⟨f,hf,ht⟩ := graph.transit i k a b
  rw [← shared_move ho h f,hf,ht]

theorem Shell.root_eq [Nonempty D] (graph : Shell J next) (ho : Function.Injective o)
    (h : Invariant o J C) (i : V) :
    (Fintype.card V:ℝ) * incident (weight x q) C i = 4/3 * mass (weight x q) C := by
  rw [← incident_total]
  have he (j : V) : incident (weight x q) C j = incident (weight x q) C i := by
    obtain ⟨f,rfl⟩ := graph.nodes i j
    exact incident_move ho h f i
  simp only [he,sum_const,card_univ,nsmul_eq_mul]

theorem Shell.local_bound [Nonempty D] (graph : Shell J next) (ho : Function.Injective o)
    (h : Invariant o J C) (hc : mass (weight x q) C ≤ (3/4)*Fintype.card V*r) (i : V) :
    incident (weight x q) C i ≤ r := by
  have : Nonempty V := ⟨i⟩
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card V : ℝ) by positivity)
  rw [graph.root_eq ho h]
  linarith

end Kondo
