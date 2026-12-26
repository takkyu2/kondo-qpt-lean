module

public import Kondo.CenterShape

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
  {D : Module.End ℝ (List (Field X) → ℝ)} {ε k M l b α β : ℝ}
  {G : List (Field X) → ℝ} {C : Field X → Field X → ℝ}
  {p : Routes X} {d : Tariff r} {h : Pack s}

def Tariff.slope (d : Tariff r) (p : Routes X) (A : List (Field X)) :=
  d.one + 2*d.two*p.sum A

def Tariff.gain (d : Tariff r) (p : Routes X) (A : List (Field X)) (x : X) :=
  p.single x*d.slope p A + d.two*p.both x

def Tariff.bump (d : Tariff r) (p : Routes X) (A : List (Field X)) (x : X) :=
  3*d.gain p A x + 6*d.two*p.single x^2

omit [Fintype X] in
theorem Tariff.inc (d : Tariff r) (p : Routes X) (e : ℝ) (W A : List (Field X)) (z : Field X) :
    d.atWord p e W (z::A) = d.atWord p e W A + d.gain p A z.2.1 := by
  simp only [atWord,gain,slope,Routes.sum_cons,Routes.sum₂_cons]
  ring

omit [Fintype X] in
theorem Tariff.gain₀ (d : Tariff r) (p : Routes X) (A : List (Field X)) (x : X) :
    0 ≤ d.slope p A ∧ 0 ≤ d.gain p A x := by
  have ho := d.o0
  have ht := d.t0
  have hs := p.sn x
  have hb := p.bn x
  have ha := (p.nonneg A).1
  unfold gain slope
  constructor <;> positivity

omit [Fintype X] in
theorem Tariff.bump₀ (d : Tariff r) (p : Routes X) (A : List (Field X)) (x : X) :
    d.gain p A x ≤ d.bump p A x := by
  unfold bump
  linarith only [(d.gain₀ p A x).2,mul_nonneg d.t0 (sq_nonneg (p.single x))]

omit [Fintype X] in
theorem Tariff.cubic (d : Tariff r) (p : Routes X) (e : ℝ) (W A : List (Field X))
    (o : Bool) (x : X) (t : Bool) :
    d.atWord p e W (Hub.cubic o x t ++ A) = d.atWord p e W A + d.bump p A x := by
  simp only [Hub.cubic,List.cons_append,List.nil_append,atWord,Routes.sum₂_cons,Routes.sum_cons,
    bump,gain,slope]
  ring

omit [Fintype X] in
@[simp] theorem Tariff.empty (d : Tariff r) (p : Routes X) (e : ℝ) (W : List (Field X)) :
    d.atWord p e W [] = d.base e W := by simp [atWord]

omit [Fintype X] in
theorem Tariff.nn (d : Tariff r) (p : Routes X) (e : ℝ) (W A : List (Field X)) :
    0 ≤ d.atWord p e W A := by
  apply le_trans _ ((d.charge p e W).init A)
  rw [empty,base]
  split
  · exact d.e0
  exact d.e0.trans d.eo

theorem Pack.push_even (h : Pack s) (hz : shade e h.tail = 1) (z : Field X) :
    (h.push z).w r e m = h.w r e m * r^2 := by
  norm_num [Pack.w,mass,Pack.push,shade_cons,hz,pow_succ]
  ring

theorem Tariff.push (d : Tariff r) (p : Routes X) (h : Pack s)
    (hr : 0 < r) (h1 : r ≤ 1) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (e : ℝ) (A : List (Field X)) (z : Field X) :
    (h.push z).w r e m * (M + d.atWord p e (h.push z).tail A) ≤
    h.w r e m * (M + d.atWord p e h.tail A) := by
  have hw := h.push_le hr h1 hm e z
  have hh : (h.push z).w r e m * d.base e (h.push z).tail ≤
      h.w r e m * d.base e h.tail := by
    by_cases hz : shade e h.tail = 1
    · rw [h.push_even hz]
      norm_num [base,Pack.push,shade_cons,hz]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left d.oe (h.w_pos hr hm e)
    rw [base,base,ite_eq_right hz]
    exact mul_le_mul hw (by split;exact d.eo;exact le_rfl)
      (by split;exact d.e0;exact d.e0.trans d.eo) (h.w_pos hr hm e)
  unfold atWord
  linarith only [hh,mul_le_mul_of_nonneg_right hw hM,
    mul_le_mul_of_nonneg_right hw (mul_nonneg d.o0 (p.nonneg A).1),
    mul_le_mul_of_nonneg_right hw (mul_nonneg d.t0 (p.nonneg A).2)]

end Gas.Hub

end Kondo
