module

public import Kondo.Locality

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {C : Table V} {X : Op V}

def hits (i : V) (s : Finset (Pattern V)) := s.filter fun I => I i ≠ 0
def avoids (i : V) (s : Finset (Pattern V)) := s.filter fun I => I i = 0

def rooted (C : Table V) (i : V) := ∑ I ∈ hits i univ, C I

def rightOnly (C : Table V) (i j : V) := ∑ I ∈ hits j (avoids i univ), C I

def outside (C : Table V) (i j : V) := ∑ I ∈ avoids j (avoids i univ), C I

def clip (C : Table V) (i j : V) := rooted C i + rightOnly C i j

omit [Fintype V] in
theorem root_split (C : Table V) (i : V) (s : Finset (Pattern V)) :
    ∑ I ∈ s, C I = (∑ I ∈ hits i s, C I) + ∑ I ∈ avoids i s, C I := by
  rw [add_comm]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem rooted_sum (C : Table V) (i : V) :
    totalC C = rooted C i + ∑ I ∈ avoids i univ, C I := root_split C i _

theorem clip_sum (C : Table V) (i j : V) :
    totalC C = clip C i j + outside C i j := by
  rw [rooted_sum C i,root_split C j,← add_assoc]; rfl

theorem Cluster.root_nil (h : Cluster o C) (i : V) :
    rooted C i * rooted C i = 0 :=
  h.root_square i fun _ hi => (mem_filter.mp hi).2

theorem Cluster.right_nil (h : Cluster o C) (i j : V) :
    rightOnly C i j * rightOnly C i j = 0 :=
  h.root_square j fun _ hi => (mem_filter.mp hi).2

theorem Cluster.left_right (ho : Function.Injective o) (h : Cluster o C) (i j : V) :
    Commute (rooted C i) (rightOnly C i j) := Cluster.partial_comm ho h h _ _

theorem Cluster.clip_out (ho : Function.Injective o) (h : Cluster o C) (i j : V) :
    Commute (clip C i j) (outside C i j) :=
  (Cluster.partial_comm ho h h _ _).add_left (Cluster.partial_comm ho h h _ _)

theorem Exterior.outside_comm (ho : Function.Injective o) (h : Cluster o C) {i j : V}
    (hx : Exterior o {i,j} X) : Commute (outside C i j) X := by
  apply hx.far_sum ho h
  intro I hi k hk
  have he := mem_filter.mp hi
  rcases mem_insert.mp hk with rfl | ht
  · exact (mem_filter.mp he.1).2
  · rw [mem_singleton.mp ht]; exact he.2

theorem dress_clip (ho : Function.Injective o) (h : Cluster o C) {i j : V}
    (hx : Exterior o {i,j} X) : dressed C X = dress (clip C i j) X := by
  rw [dressed,clip_sum C i j,dress_join (h.clip_out ho i j),dress_fixed (hx.outside_comm ho h)]

theorem dress_edge (ho : Function.Injective o) (h : Cluster o C) {i j : V}
    (hx : Exterior o {i,j} X) :
    dressed C X = dress (rooted C i) (dress (rightOnly C i j) X) := by
  rw [dress_clip ho h hx,clip,dress_join (h.left_right ho i j)]

theorem dress_P (ho : Function.Injective o) (h : Cluster o C) (i : V) :
    dressed C (P i) = P i - rooted C i := by
  have hoff : Commute (∑ I ∈ avoids i univ, C I) (P i) := by
    change _ * _ = _ * _
    rw [Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun I hi => (h.pure I).off (mem_filter.mp hi).2 evenP
  have hl : P i * rooted C i = 0 := by
    rw [rooted,Finset.mul_sum]
    exact sum_eq_zero fun I hi => (h.pure I).no_return (mem_filter.mp hi).2
  have hr : rooted C i * P i = rooted C i := by
    rw [rooted,Finset.sum_mul]
    exact sum_congr rfl fun I hi => (h.pure I).leg (mem_filter.mp hi).2
  have he : Commute (rooted C i) (∑ I ∈ avoids i univ, C I) := Cluster.partial_comm ho h h _ _
  rw [dressed,rooted_sum C i,dress_join he,dress_fixed hoff,dress_short (h.root_nil _),
    sub_mul,one_mul,hr,mul_add,mul_one,sub_mul,hl,h.root_nil,sub_zero,add_zero]

end Kondo
