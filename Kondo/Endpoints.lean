module

public import Kondo.Bundles

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}
  {C D E : Table V} {η : V → ℝ}


def side (i j : V) := hits i (avoids j univ)
def joint (i j : V) := hits j (hits i univ)
def oneEnd (C : Table V) (i j : V) := ∑ I ∈ side i j, C I
def twoEnds (C : Table V) (i j : V) := ∑ I ∈ joint i j, C I

theorem side_iff : I ∈ side i j ↔ I i ≠ 0 ∧ I j = 0 := by
  simp [side,hits,avoids,and_comm]
theorem joint_iff : I ∈ joint i j ↔ I i ≠ 0 ∧ I j ≠ 0 := by simp [joint,hits]

theorem joint_symm (i j : V) : joint i j = joint j i := by
  ext
  simp only [joint_iff,and_comm]

theorem two_swap (C : Table V) (i j : V) : twoEnds C i j = twoEnds C j i := by
  rw [twoEnds,joint_symm,twoEnds]

theorem one_add (C D : Table V) (i j : V) :
    oneEnd (C+D) i j = oneEnd C i j + oneEnd D i j := by simp [oneEnd,sum_add_distrib]
theorem two_add (C D : Table V) (i j : V) :
    twoEnds (C+D) i j = twoEnds C i j + twoEnds D i j := by simp [twoEnds,sum_add_distrib]

theorem root_end (C : Table V) (i j : V) : rooted C i = twoEnds C i j + oneEnd C i j := by
  have he : avoids j (hits i univ) = side i j := by
    ext I
    simp [side_iff,avoids,hits]
  rw [rooted,root_split C j,he]
  rfl

theorem Cluster.ends_comm (ho : Function.Injective o) (hc : Cluster o C) (i j : V) :
    Commute (oneEnd C i j) (oneEnd C j i) := Cluster.partial_comm ho hc hc _ _

theorem Cluster.one_src (hc : Cluster o C) (i j : V) :
    oneEnd C i j * P i = oneEnd C i j := by
  rw [oneEnd,Finset.sum_mul]
  exact sum_congr rfl fun I hi => (hc.pure I).leg (side_iff.mp hi).1

theorem Cluster.one_dst (hc : Cluster o C) (i j : V) :
    P i * oneEnd C i j = 0 := by
  rw [oneEnd,Finset.mul_sum]
  exact sum_eq_zero fun I hi => (hc.pure I).no_return (side_iff.mp hi).1

theorem Cluster.one_off (hc : Cluster o C) (i j : V) :
    P i * oneEnd C j i = oneEnd C j i * P i := by
  rw [oneEnd,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun I hi => ((hc.pure I).off (side_iff.mp hi).2 evenP).symm

theorem Cluster.two_src (hc : Cluster o C) (i j : V) :
    twoEnds C i j * P i = twoEnds C i j := by
  rw [twoEnds,Finset.sum_mul]
  exact sum_congr rfl fun I hi => (hc.pure I).leg (joint_iff.mp hi).1

theorem Cluster.two_dst (hc : Cluster o C) (i j : V) :
    P i * twoEnds C i j = 0 := by
  rw [twoEnds,Finset.mul_sum]
  exact sum_eq_zero fun I hi => (hc.pure I).no_return (joint_iff.mp hi).1

theorem Cluster.ends_vanish (hc : Cluster o C) (i j : V) :
    twoEnds C i j * oneEnd C j i = 0 := by
  rw [two_swap,← hc.two_src j i,mul_assoc,hc.one_dst,mul_zero]

def pre (C : Table V) (i j : V) : Op V :=
  1 + oneEnd C i j + oneEnd C j i + twoEnds C i j + oneEnd C i j * oneEnd C j i

def post (C : Table V) (i j : V) : Op V :=
  1 - oneEnd C i j - oneEnd C j i - twoEnds C i j + oneEnd C i j * oneEnd C j i

theorem Cluster.pre_symm (ho : Function.Injective o) (hc : Cluster o C) (i j : V) :
    pre C i j = pre C j i := by
  rw [pre,pre,two_swap C i j,(hc.ends_comm ho i j).eq]
  abel

theorem Cluster.post_symm (ho : Function.Injective o) (hc : Cluster o C) (i j : V) :
    post C i j = post C j i := by
  rw [post,post,two_swap C i j,(hc.ends_comm ho i j).eq]
  abel

theorem Cluster.edge_dress (ho : Function.Injective o) (hc : Cluster o C) (i j : V) :
    dressed C (bond o i j) = post C i j * bond o i j * pre C i j := by
  rw [dress_edge ho hc (inside_bond ho i j).exterior,
    dress_short (hc.root_nil _),dress_short (hc.right_nil _ _),root_end C i j]
  change (1 - (twoEnds C i j + oneEnd C i j)) *
    ((1 - oneEnd C j i) * bond o i j * (1 + oneEnd C j i)) *
    (1 + (twoEnds C i j + oneEnd C i j)) = _
  have hl : (1 - (twoEnds C i j + oneEnd C i j)) * (1 - oneEnd C j i) =
      post C i j := by
    rw [post,sub_mul,one_mul,mul_sub,mul_one,add_mul,hc.ends_vanish]
    abel
  have hr : (1 + oneEnd C j i) * (1 + (twoEnds C i j + oneEnd C i j)) =
      pre C i j := by
    have he : Commute (twoEnds C i j + oneEnd C i j) (oneEnd C j i) := by
      rw [← root_end]
      exact hc.left_right ho i j
    rw [pre,add_mul,one_mul,mul_add,mul_one,← he.eq,add_mul,hc.ends_vanish]
    abel
  rw [← hl,← hr]
  simp only [mul_assoc]

end Kondo
