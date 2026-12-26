module

public import Kondo.Motion

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {I : Pattern V} {A : Op V}

theorem move_active (σ : Equiv.Perm V) (I : Pattern V) :
    active (move σ I) = (active I).image σ := by
  ext i
  obtain ⟨i,rfl⟩ := σ.surjective i
  simp [σ.injective.eq_iff]

theorem move_sign (σ : Equiv.Perm V) (I : Pattern V) : signPat (move σ I) = signPat I := by
  unfold signPat
  rw [← Equiv.prod_comp σ (fun i => if move σ I i = 2 then (-1:ℝ) else 1)]
  simp

theorem move_modes (σ : Equiv.Perm V) (I : Pattern V) (a : Tag) :
    modes (move σ I) a = (modes I a).image σ := by
  ext i
  obtain ⟨i,rfl⟩ := σ.surjective i
  simp [σ.injective.eq_iff]

@[simp] theorem move_qCount (σ : Equiv.Perm V) (I : Pattern V) :
    qCount (move σ I) = qCount I := by
  rw [qCount,qCount,move_modes,card_image_of_injective _ σ.injective]

@[simp] theorem move_tCount (σ : Equiv.Perm V) (I : Pattern V) :
    tCount (move σ I) = tCount I := by
  rw [tCount,tCount,move_modes,card_image_of_injective _ σ.injective]

@[simp] theorem move_cost (σ : Equiv.Perm V) (I : Pattern V) :
    cost (move σ I) = cost I := by simp [cost]

@[simp] theorem move_level (σ : Equiv.Perm V) (I : Pattern V) (g u : ℝ) :
    level (move σ I) g u = level I g u := by simp [level]

namespace Motion

variable {J : V → V → ℝ} (f : Motion J)

theorem on_block (ho : Function.Injective o) (I : Pattern V) :
    f.act o (block I) = block (move f.site I) := by
  have he (K : Pattern V) : block (move f.site K) * f.act o (block K) = f.act o (block K) := by
    apply recover_block
    intro i
    obtain ⟨i,rfl⟩ := f.site.surjective i
    rw [move_at,← f.on_part ho,← map_mul,partAt_block,ite_eq_left rfl]
  have ht : (∑ K, f.act o (block K)) = 1 := by rw [← map_sum,block_sum,map_one]
  symm
  calc
    _ = block (move f.site I) * (∑ K, f.act o (block K)) := by rw [ht,mul_one]
    _ = _ := by
      rw [Finset.mul_sum,sum_eq_single I]
      · exact he I
      · intro K _ hk
        rw [← he K,← mul_assoc,block_orth ((move f.site).injective.ne (Ne.symm hk)),zero_mul]
      · simp

theorem vacuum_fix (ho : Function.Injective o) :
    f.act o (block 0) = block 0 := by rw [f.on_block ho,move_zero]

theorem on_eval (ho : Function.Injective o) (A : Op V) :
    vacEval V (f.act o A) = vacEval V A := by
  have ht := congrArg (f.act o) (vac_compress A)
  rw [map_mul,map_mul,map_smul,f.vacuum_fix ho,vac_compress] at ht
  simpa only [map_smul,smul_eq_mul,vacProject,mul_one] using congrArg (vacEval V) ht

theorem on_norm (ho : Function.Injective o) (A : Op V) :
    vacNorm (f.act o A) = vacNorm A := by
  rw [vacNorm,← f.transpose,← map_mul,f.on_eval ho]; rfl

theorem on_pure (ho : Function.Injective o) (ha : Pure o I A) :
    Pure o (move f.site I) (f.act o A) := by
  constructor
  · rw [move_active,← f.on_empty ho,← map_mul,ha.src]
  · intro j
    obtain ⟨i,rfl⟩ := f.site.surjective j
    rw [move_at]
    intro hi
    rw [← f.on_part ho,← map_mul,ha.dst i hi]
  · intro j
    obtain ⟨i,rfl⟩ := f.site.surjective j
    rw [move_at,move_sign]
    intro hi p Y hY
    have he := congrArg (f.act o) (ha.away i hi p Y hY)
    have hl : f.act o (place o i p Y) =
        (if p then f.sign i else 1) • place o (f.site i) p Y :=
      transport_place ho f.site f.sq i hY
    have hn : (if p then f.sign i else 1) ≠ 0 := by
      split
      · exact left_ne_zero_of_mul_eq_one (f.sq i)
      · exact one_ne_zero
    rw [map_mul,map_smul,map_mul,hl,mul_smul_comm,smul_mul_assoc,
      smul_comm (if p then signPat I else 1)] at he
    exact smul_right_injective _ hn he

theorem on_piece (ho : Function.Injective o) (I : Pattern V) (A : Op V) :
    f.act o (piece o I A) = piece o (move f.site I) (f.act o A) := by
  apply Pure.unique ho (f.on_pure ho (piece_pure _ ho _ _)) (piece_pure _ ho _ _)
  rw [piece_column, ← f.vacuum_fix ho,← map_mul,piece_column,map_mul,map_mul,f.on_block ho]

end Motion
end Kondo
