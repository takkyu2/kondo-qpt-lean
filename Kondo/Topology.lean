module

public import Kondo.Shrink

@[expose] public section

noncomputable section

open Classical Matrix Finset
open NormedSpace

namespace Kondo

variable {V : Type} [Fintype V]

@[fun_prop] theorem cont_vacEval (V : Type) [Fintype V] : Continuous (vacEval V) :=
  (vacEval V).continuous_of_finiteDimensional

@[fun_prop] theorem cont_vacNorm (V : Type) [Fintype V] :
    Continuous (vacNorm (V := V)) := by
  exact Real.continuous_sqrt.comp ((cont_vacEval V).comp
    (continuous_id.matrix_transpose.mul continuous_id))

@[fun_prop] theorem cont_totalC (V : Type) [Fintype V] :
    Continuous (totalC (V := V)) := by
  unfold totalC; fun_prop

open scoped Matrix.Norms.Operator in
theorem cont_exp_mat (V : Type) [Fintype V] : Continuous (exp (𝔸 := Op V)) :=
  NormedSpace.exp_continuous

theorem cont_dressed (X : Op V) : Continuous (fun C : Table V => dressed C X) :=
  (((cont_exp_mat V).comp (cont_totalC V).neg).mul continuous_const).mul
    ((cont_exp_mat V).comp (cont_totalC V))

@[fun_prop] theorem cont_create (o : V → ℕ) : Continuous (create o) := by
  unfold create; fun_prop

theorem cont_drive (o : V → ℕ) (g u : ℝ) : Continuous (drive o g u) := by
  apply continuous_pi
  intro I
  by_cases h : I = 0
  · simp [drive,h,continuous_const]
  simp only [drive,ite_eq_right h,piece]
  fun_prop

@[fun_prop] theorem cont_kt (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) :
    Continuous (kt o J g u) := (cont_drive o g u).comp (cont_dressed _)

@[fun_prop] theorem cont_mass (w : Pattern V → ℝ) : Continuous (mass w) := by
  unfold mass; fun_prop

theorem cont_rootMass (w : Pattern V → ℝ) (i : V) :
    Continuous (fun C => rootMass w C i) := by
  unfold rootMass; fun_prop

theorem pure_eqn (o : V → ℕ) (I : Pattern V) (A : Op V) :
    Pure o I A ↔ A * emptyAt (active I) = A ∧
      (∀ i, I i ≠ 0 → partAt i (I i) * A = A) ∧
      (∀ i, I i = 0 → ∀ p B, Graded p B →
        A * place o i p B = (if p then signPat I else 1) • (place o i p B * A)) :=
  ⟨fun h => ⟨h.src,h.dst,h.away⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem closed_pure (o : V → ℕ) (I : Pattern V) :
    IsClosed {C : Table V | Pure o I (C I)} := by
  simp only [pure_eqn,Set.ofPred_and,Set.ofPred_forall]
  repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro
  all_goals apply isClosed_eq <;> fun_prop

theorem cluster_eqn (o : V → ℕ) (C : Table V) :
    Cluster o C ↔ (∀ I, Pure o I (C I)) ∧ (∀ I, signPat I ≠ 1 → C I = 0) ∧ C 0 = 0 :=
  ⟨fun h => ⟨h.pure,h.even,h.nil⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem closed_cluster (o : V → ℕ) : IsClosed {C : Table V | Cluster o C} := by
  simp only [cluster_eqn,Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_iInter (closed_pure o)).inter (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun I => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply I) continuous_const
  · exact isClosed_eq (continuous_apply 0) continuous_const

theorem good_eqn (o : V → ℕ) (C : Table V) :
    Good o C ↔ Cluster o C ∧ Internal (totalC C) :=
  ⟨fun h => ⟨h.toCluster,h.intern⟩,fun h => ⟨h.1,h.2⟩⟩

theorem closed_good (o : V → ℕ) : IsClosed {C : Table V | Good o C} := by
  simp only [good_eqn,Internal,Commute,SemiconjBy,Set.ofPred_and]
  refine (closed_cluster o).inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  all_goals apply isClosed_eq <;> fun_prop

theorem closed_patch (w : Pattern V → ℝ) (o : V → ℕ) (r : ℝ) : IsClosed (patch w o r) := by
  simp only [patch,Set.ofPred_and,Set.ofPred_forall]
  exact (closed_good o).inter (isClosed_iInter fun i => isClosed_le
    (cont_rootMass w i) continuous_const)

end Kondo
