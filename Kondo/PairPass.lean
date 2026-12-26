module

public import Kondo.PairSpace
public import Kondo.PairCompact
public import Kondo.Transfer

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pairing

open Plane

variable {L : ℕ} {g u a k ε : ℝ} {d : Axis}
  {I D V : Type} [Fintype I] [Fintype D] [Fintype V] {p : I → V} {q : D → V}

variable {B : Plane.Table} {φ : ℕ → ℕ}
  {ω : ∀ n, Op (Honey n) →ₗ[ℝ] ℝ}

theorem weight_limit {X : ℕ → Plane.Table}
    (h : ∀ s t x, Tendsto (fun n => X n s t x) atTop (𝓝 (B s t x)))
    (d : Axis) (c : Bool) (x : Pt) (s t : Finset Pt) (α β : Pt → ℝ) :
    Tendsto (fun n => weight d c x s t α β (X n)) atTop (𝓝 (weight d c x s t α β B)) := by
  exact tendsto_finsetSum s fun i _ => tendsto_finsetSum t fun j _ =>
    ((h false c (x+i-j+step d)).sub (h true c (x+i-j))).const_mul (α i*β j)

theorem pass (hg : 0 < g) (hg' : g ≤ 1) (ha : 0 < a) (hl : a ≤ 1/512)
    (hw : ∀ L, Ground (H (ordering _) (honeyJ L) g 0) (ω L))
    (hφ : Tendsto φ atTop atTop)
    (h : ∀ s t x, Tendsto (fun n => record (φ n) g a (ω (φ n)) s t x) atTop (𝓝 (B s t x))) :
    Edges B (amp a) := by
  have hh (d : Axis) (c : Bool) : Test (grad B d c) (amp a) := by
    intro x s t α β
    apply le_of_forall_pos_le_add
    intro δ hd
    apply le_of_tendsto ((weight_limit (X := fun n => record (φ n) g a (ω (φ n)))
      h d c x s t α β).pow 2)
    have hc : 0 < 256/(a*g)^2 := by positivity
    filter_upwards [hφ.eventually (reported hg hg' ha hl d c x s t α β (div_pos hd hc))]
      with n hn
    have hr := hn _ (hw (φ n))
    rw [mul_div_cancel₀ _ hc.ne'] at hr
    exact hr
  refine ⟨amp_nn _,fun t => ⟨?_,?_⟩⟩
  · rw [show (fun x => B false t x - B true t x) = grad B 0 t by
      funext x
      rw [grad,show step 0 = 0 by rfl,add_zero]]
    exact hh 0 t
  intro s
  cases s
  · exact hh 2 t
  exact hh 1 t

end Pairing

end Kondo
