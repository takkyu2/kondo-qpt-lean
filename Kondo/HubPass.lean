module

public import Kondo.HubReady

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L K : X → X → ℝ} {u r e m a T : ℝ} {s : Spins π} {S : Finset V}
  {f : Obs X} {W A : List (Field X)} {v : View J F L} {c : Rates X V}
  {q o t : Bool} {x y : X} {B : Series X}

variable {M : ℝ} {C : Field X → Field X → ℝ}

omit [Fintype X] in
theorem test_add {G H : List (Field X) → ℝ} {a b : ℝ}
    (h : Noise.Test C 4 8 a G) (k : Noise.Test C 4 8 b H) :
    Noise.Test C 4 8 (a+b) (fun A => G A + H A) := h.add k

omit [Fintype X] in
theorem test_mul {G : List (Field X) → ℝ} {a b c : ℝ}
    (h : Noise.Test C 4 8 a G) (hl : |c| * a ≤ b) :
    Noise.Test C 4 8 b (fun A => c * G A) :=
  Noise.Test.mono (by norm_num) (by norm_num) (h.smul c) hl

omit [Fintype X] in
theorem test_sum {D : Type} [Fintype D] (G : D → List (Field X) → ℝ) (a : D → ℝ)
    (h : ∀ i, Noise.Test C 4 8 (a i) (G i)) :
    Noise.Test C 4 8 (∑ i, a i) (fun A => ∑ i, G i A) := by
  rw [show (fun A => ∑ i, G i A) = ∑ i, G i by ext; simp]
  exact Noise.test_sum _ (fun i _ => h i)

theorem Stage.pass_test (h : Stage c π r u v) (o : Bool) (x : X) (t : Bool)
    {G : Obs X → List (Field X) → ℝ} (ha : 0 ≤ a)
    (hi : ∀ y i, Noise.Test C 4 8 (4*a) (G (addAt y (some i) f))) :
    Noise.Test C 4 8 (36*c.j*(∑ y, c.H x y)*a) (pass J (F-L) o x t G f) := by
  have hj := h.jp
  have he : 36*c.j*(∑ y, c.H x y)*a = ∑ y, c.H x y * (∑ _i : Dir, 12*c.j*a) := by
    simp [Dir,← Finset.sum_mul]; ring
  rw [he]
  unfold pass
  refine test_sum _ _ fun y => test_mul (test_sum _ (fun _ => 12*c.j*a) fun i => ?_) ?_
  · refine test_mul ((hi y i).head _) ?_
    rw [abs_mul,abs_twist,mul_one]
    linarith only [mul_le_mul_of_nonneg_right (h.j4 y i) ha]
  exact mul_le_mul_of_nonneg_right (h.high _ _ _) (sum_nonneg fun _ _ => by positivity)

theorem Stage.toss_test (h : Stage c π r u v) (o : Bool) (x : X) (t : Bool)
    {G : List (Field X) → ℝ} (ha : 0 ≤ a) (hi : Noise.Test C 4 8 a G) :
    Noise.Test C 4 8 (2000*|u| *(∑ y, c.H x y)*a) (toss u (F-L) o x t G) := by
  have he : 2000*|u| *(∑ y, c.H x y)*a = ∑ y, (c.H x y * |u|) * (2000*a) := by
    rw [← Finset.sum_mul,← Finset.sum_mul]; ring
  rw [he]
  unfold toss
  refine test_sum _ _ fun y => test_mul (a := 2000*a) ?_ ?_
  · have hp := (hi.head (o,y,t)).smul ((2:ℝ)⁻¹)
    have hq := (hi.prefix (cubic o y t)).smul (-1)
    refine Noise.Test.mono (by norm_num) (by norm_num) ?_ (show
      |(2:ℝ)⁻¹| * (a*(4+8)) + |(-1:ℝ)| * (a*(4+8)^(cubic o y t).length) ≤ 2000*a by
        norm_num [cubic]; linarith)
    convert hp.add hq using 1
    ext A
    simp [div_eq_inv_mul,sub_eq_add_neg]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.high _ _ _) (abs_nonneg _)) (by positivity)

end Gas.Hub

end Kondo
