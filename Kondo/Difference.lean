module

public import Kondo.Simpson
public import Kondo.Bond

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {C D : Table V} {X : Op V} {i j : V}

def mid (C D : Table V) : Table V := (1/2:ℝ) • C + (1/2:ℝ) • D

theorem total_mid (C D : Table V) :
    totalC (mid C D) = (1/2:ℝ) • totalC (D-C) + totalC C := by
  rw [mid,total_add,total_sub,total_scale,total_scale]
  module

theorem comm_clip (ho : Function.Injective o) (h : Cluster o C)
    (hx : Exterior o {i,j} X) : comm X (totalC C) = comm X (clip C i j) := by
  rw [clip_sum C i j,comm,comm,mul_add,add_mul,(hx.outside_comm ho h).eq]
  abel

theorem scaled_clip (ho : Function.Injective o) (h : Cluster o C)
    (hx : Exterior o {i,j} X) (t : ℝ) :
    dress (t • totalC C) X = dress (t • clip C i j) X := by
  rw [clip_sum C i j,smul_add,dress_join (((h.clip_out ho i j).smul_left t).smul_right t),
    dress_fixed ((hx.outside_comm ho h).smul_left t)]

theorem simpson_edge (ho : Function.Injective o) (h : Cluster o C)
    (hx : Exterior o {i,j} X) :
    dressed C X - X =
      (1/6:ℝ) • comm X (totalC C) +
      (2/3:ℝ) • comm (dressed ((1/2:ℝ) • C) X) (totalC C) +
      (1/6:ℝ) • comm (dressed C X) (totalC C) := by
  have hc := cube_short (h.root_nil i) (h.right_nil i j) (h.left_right ho i j)
  rw [comm_clip ho h hx,comm_clip ho h (hx.transformed (h.smul _)),
    comm_clip ho h (hx.transformed h),dress_clip ho h hx,dressed,total_scale,scaled_clip ho h hx]
  exact simpson_cubic hc X

theorem diff_edge (ho : Function.Injective o) (h : Cluster o C) (k : Cluster o D)
    (hx : Exterior o {i,j} X) :
    dressed D X - dressed C X =
      (1/6:ℝ) • comm (dressed C X) (totalC (D-C)) +
      (2/3:ℝ) • comm (dressed (mid C D) X) (totalC (D-C)) +
      (1/6:ℝ) • comm (dressed D X) (totalC (D-C)) := by
  have ht : Commute (totalC (D-C)) (totalC C) := Cluster.partial_comm ho (k.sub h) h _ _
  have he : totalC D = totalC (D-C) + totalC C := by rw [total_sub,sub_add_cancel]
  have hd : dressed D X = dressed (D-C) (dressed C X) := by
    rw [dressed,he,dress_join ht]; rfl
  have hm : dressed (mid C D) X = dressed ((1/2:ℝ) • (D-C)) (dressed C X) := by
    rw [dressed,total_mid,dress_join (ht.smul_left _),dressed,total_scale]; rfl
  rw [hd,hm]
  exact simpson_edge ho (k.sub h) (hx.transformed h)

theorem diff_kinetic (ho : Function.Injective o) (h : Cluster o C) (k : Cluster o D)
    (J : V → V → ℝ) :
    dressed D (kinetic o J) - dressed C (kinetic o J) =
      (1/6:ℝ) • comm (dressed C (kinetic o J)) (totalC (D-C)) +
      (2/3:ℝ) • comm (dressed (mid C D) (kinetic o J)) (totalC (D-C)) +
      (1/6:ℝ) • comm (dressed D (kinetic o J)) (totalC (D-C)) := by
  simp only [kinetic_link,dressed,dress_smul,dress_sum,comm_sum,comm_smul,Finset.smul_sum,
    ← Finset.sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hd := diff_edge ho h k (inside_link ho i j).exterior
  simpa only [dressed,smul_sub,smul_add,smul_comm (J i j)] using
    congrArg (fun Y : Op V => J i j • Y) hd

end Kondo
