module

public import Kondo.MassLap
public import Kondo.Magnet
public import Kondo.SignedCov

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Readout

variable {V : Type} [Fintype V] {J K U : V → V → ℝ} {η f g v w e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ}

variable {D : Type} {next : V → D → V}

theorem regular [Nonempty D] [Nonempty V] (hj : Shell J next)
    (hk : ∀ i j, K i j = K j i) (ha : ∀ m : Motion J, ∀ i j, K (m.site i) (m.site j) = K i j)
    (i : V) : degree K i = offMass K / Fintype.card V := by
  have hb (j : V) : degree K i = degree K j := by
    obtain ⟨m,hm⟩ := hj.nodes i j
    rw [← hm,degree,degree,← Equiv.sum_comp m.site (links K (m.site i))]
    simp only [links,EmbeddingLike.apply_eq_iff_eq,ha]
  apply (eq_div_iff (by positivity : (Fintype.card V : ℝ) ≠ 0)).mpr
  rw [mul_comm,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_congr rfl fun j _ => ?_
  rw [hb j]
  exact sum_congr rfl fun k _ => by rw [links,hk j k]

def current (K : V → V → ℝ) (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) :=
  fun i j => K i j * (η i * η j * zz ω i j)

theorem current_symm (hk : ∀ i j, K i j = K j i) (hw : State ω)
    (η : V → ℝ) (i j : V) : current K η ω i j = current K η ω j i := by
  rw [current,hk i j,hw.spin_form.2.1 i j,mul_comm (η i)]
  rfl

theorem current_sum (hk : ∀ i j, K i j = K j i) (η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) :
    offMass (current K η ω) = offMoment K η ω := by
  rw [offMass,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [current,hk i j,eq_comm (a := j)]

variable {o : V → ℕ} {g u d : ℝ}

theorem current_eq (hf : FiniteLaw (H o J g u) η) (hw : Ground (H o J g u) ω)
    (hp : ∀ i, η i * η i = 1) (K : V → V → ℝ) (i j : V) :
    current K η ω i j = K i j * |zz ω i j| := by
  have h : η i * η j * zz ω i j = |zz ω i j| := by
    have hh := ((hf.2 ω hw).2 i j).1
    apply le_antisymm
    · apply le_of_sq_le_sq _ (abs_nonneg _)
      rw [sq_abs,mul_pow,mul_pow,sq (η i),sq (η j),hp,hp,one_mul,one_mul]
    · apply le_of_sq_le_sq _ hh.le
      rw [sq_abs,mul_pow,mul_pow,sq (η i),sq (η j),hp,hp,one_mul,one_mul]
  rw [current,h]

theorem current_reg [Nonempty D] [Nonempty V] (hj : Shell J next)
    (hf : FiniteLaw (H o J g u) η) (hw : Ground (H o J g u) ω) (ho : Function.Injective o)
    (hp : ∀ i, η i * η i = 1) (hd : 0 < d) (i : V) :
    degree (current (freeK J d) η ω) i = offMoment (freeK J d) η ω / Fintype.card V := by
  have hk := DOS.kernel_symmetric hj.refl d
  rw [← current_sum hk]
  apply regular hj (current_symm hk hw.1.1 η)
  intro m p q
  rw [current_eq hf hw hp,current_eq hf hw hp,Mirror.cov_kernel m.site hj.refl
    hj.refl m.sq m.hop hd,hf.moves ho hw m]

end Readout

end Kondo
