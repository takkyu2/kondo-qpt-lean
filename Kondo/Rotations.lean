module

public import Kondo.EtaSpin
public import Kondo.Average

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {η : V → ℝ} {A B : Op V} {C D : Table V}

/-- Simultaneous scalar for physical spin and staggered charge rotations. -/
def Scalar (η : V → ℝ) (A : Op V) : Prop :=
  Internal A ∧ Commute A (weighted η pairUp) ∧ Commute A (weighted η pairUpᵀ)

theorem Scalar.piece (ho : Function.Injective o) (ha : Scalar η A) (I : Pattern V) :
    Scalar η (Kondo.piece o I A) := by
  have hp : Generator plus := ⟨even_plus,plus_P,P_plus⟩
  refine ⟨⟨piece_generator ho (X := charge) ⟨evenCharge,charge_singlet,singlet_charge⟩
    ha.1.1.symm _, piece_generator ho hp ha.1.2.1.symm _,?_⟩,
    (weighted_piece ho pair_generator ha.2.1.symm _).symm,
    (weighted_piece ho pair_generator.transpose ha.2.2.symm _).symm⟩
  have h := ha.1.2.2
  rw [total_trans] at h ⊢
  exact piece_generator ho hp.transpose h.symm _

theorem Scalar.add (ha : Scalar η A) (hb : Scalar η B) : Scalar η (A+B) :=
  ⟨⟨ha.1.1.add_left hb.1.1,ha.1.2.1.add_left hb.1.2.1,ha.1.2.2.add_left hb.1.2.2⟩,
    ha.2.1.add_left hb.2.1,ha.2.2.add_left hb.2.2⟩

theorem Scalar.smul (ha : Scalar η A) (t : ℝ) : Scalar η (t • A) :=
  ⟨⟨ha.1.1.smul_left t,ha.1.2.1.smul_left t,ha.1.2.2.smul_left t⟩,
    ha.2.1.smul_left t,ha.2.2.smul_left t⟩

def SymmetricTable (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (C : Table V) : Prop :=
  Cluster o C ∧ Invariant o J C ∧ Scalar η (totalC C)

theorem SymmetricTable.good (h : SymmetricTable o J η C) : Good o C := ⟨h.1,h.2.2.1⟩

theorem SymmetricTable.leg (ho : Function.Injective o) (h : SymmetricTable o J η C)
    (I : Pattern V) : Scalar η (C I) := by
  have ht := h.2.2.piece ho I
  rw [totalC,h.1.extract ho] at ht
  exact ht

theorem SymmetricTable.zero (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) :
    SymmetricTable o J η 0 := by
  refine ⟨Cluster.zero o,Invariant.zero o J,?_⟩
  simp [Scalar,Internal,Commute,SemiconjBy]

theorem SymmetricTable.add (h : SymmetricTable o J η C) (k : SymmetricTable o J η D) :
    SymmetricTable o J η (C+D) :=
  ⟨h.1.add k.1,h.2.1.add k.2.1,by rw [total_add]; exact h.2.2.add k.2.2⟩

theorem SymmetricTable.smul (h : SymmetricTable o J η C) (t : ℝ) :
    SymmetricTable o J η (t • C) :=
  ⟨h.1.smul _,h.2.1.smul _,by rw [total_scale]; exact h.2.2.smul _⟩

theorem SymmetricTable.map (ho : Function.Injective o) (hs : ∀ i j, J i j = J j i)
    (hb : bipartite J η) (h : SymmetricTable o J η C) (g u : ℝ) :
    SymmetricTable o J η (kt o J g u C) :=
  ⟨kt_cluster ho h.1, h.2.1.map ho g u,kt_internal ho hs h.2.2.1,
    kt_weighted ho pair_generator h.2.2.2.1 (pair_kinetic ho hs hb) g u,
    kt_weighted ho pair_generator.transpose h.2.2.2.2 (pair_kinetic_minus ho hs hb) g u⟩

theorem closed_symmetric (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) :
    IsClosed {C : Table V | SymmetricTable o J η C} := by
  simp only [SymmetricTable,Scalar,Internal,Commute,SemiconjBy,Set.ofPred_and]
  refine (closed_cluster o).inter ((closed_invariant o J).inter ?_)
  repeat' apply IsClosed.inter
  all_goals apply isClosed_eq <;> fun_prop

end Kondo
