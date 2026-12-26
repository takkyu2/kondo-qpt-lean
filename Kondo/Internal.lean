module

public import Kondo.Generator

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {C D : Table V} {g u : ℝ}

@[simp] theorem total_zero : totalC (0 : Table V) = 0 := by simp [totalC]

theorem total_add (C D : Table V) : totalC (C + D) = totalC C + totalC D := by
  simp [totalC, sum_add_distrib]

theorem total_sub (C D : Table V) : totalC (C - D) = totalC C - totalC D := by
  simp [totalC, sum_sub_distrib]

theorem total_scale (t : ℝ) (C : Table V) : totalC (t • C) = t • totalC C := by
  simp [totalC, Finset.smul_sum]

theorem kt_symmetry (ho : Function.Injective o) {X : Atom} (h : Generator X)
    (hi : Commute (totalC C) (total V X)) (hk : Commute (total V X) (kinetic o J)) :
    Commute (totalC (kt o J g u C)) (total V X) := by
  have hd := dress_algebra _ hi hk
  change _ * _ = _ * _
  rw [totalC, Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro I _
  unfold kt drive
  split
  · simp
  · exact ((piece_generator ho h hd I).smul_left _).eq

theorem kt_internal (ho : Function.Injective o) (hs : ∀ i j, J i j = J j i)
    (hi : Internal (totalC C)) : Internal (totalC (kt o J g u C)) := by
  have hp : Generator plus := ⟨even_plus,plus_P,P_plus⟩
  have hk : H o J 0 0 = kinetic o J := by simp [H]
  refine ⟨kt_symmetry ho (X := charge) ⟨evenCharge,charge_singlet,singlet_charge⟩ hi.1 ?_,
    kt_symmetry ho hp hi.2.1 ?_, ?_⟩
  · rw [← hk]; exact charge_H o J 0 0
  · rw [← hk]; exact plus_H o J 0 0
  · have hh := hi.2.2
    rw [total_trans] at hh ⊢
    apply kt_symmetry ho hp.transpose hh
    rw [← hk, ← total_trans]
    exact minus_H o J 0 0 hs

structure Good (o : V → ℕ) (C : Table V) : Prop extends Cluster o C where
  intern : Internal (totalC C)

theorem Good.zero (o : V → ℕ) : Good o 0 := by
  refine ⟨Cluster.zero o,?_⟩
  simp [Internal,Commute,SemiconjBy]

theorem Good.add (h : Good o C) (k : Good o D) : Good o (C+D) := by
  refine ⟨h.toCluster.add k.toCluster,?_⟩
  rw [total_add]
  exact ⟨h.intern.1.add_left k.intern.1, h.intern.2.1.add_left k.intern.2.1,
    h.intern.2.2.add_left k.intern.2.2⟩

theorem Good.smul (h : Good o C) (t : ℝ) : Good o (t • C) := by
  refine ⟨h.toCluster.smul t,?_⟩
  rw [total_scale]
  exact ⟨h.intern.1.smul_left t, h.intern.2.1.smul_left t, h.intern.2.2.smul_left t⟩

theorem Good.map (ho : Function.Injective o) (hs : ∀ i j, J i j = J j i) (h : Good o C) :
    Good o (kt o J g u C) := ⟨kt_cluster ho h.toCluster,kt_internal ho hs h.intern⟩

end Kondo
