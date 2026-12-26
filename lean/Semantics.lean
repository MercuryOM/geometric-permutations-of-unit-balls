import Result
noncomputable section
open scoped RealInnerProductSpace
namespace FourBalls
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {P : ι → E} {r : ℝ} {L M N : Axis E} {a b c d : ι}
set_option maxHeartbeats 1200000

theorem parametrize (o v : E) (ne : v ≠ 0) :
    ∃ (L : Axis E) (w : ℝ), 0 < w ∧ ∀ t, L.atT (w*t) = o+t • v := by
  have pos := norm_pos_iff.mpr ne
  refine ⟨⟨o,‖v‖⁻¹ • v,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),
    inv_mul_cancel₀ pos.ne']⟩,‖v‖,pos,fun t => ?_⟩
  change o+(‖v‖*t) • ‖v‖⁻¹ • v = _
  rw [smul_smul,mul_comm ‖v‖,mul_assoc,mul_inv_cancel₀ pos.ne',mul_one]

theorem attained_one (n : ℕ) :
    ∃ P : Fin n → Space 1, Separated P (1/2) ∧ (arrangements P (1/2)).ncard = 1 := by
  let Q := fun i : Fin n => (i.val : ℝ) • unit (0 : Fin 1)
  have h : Separated Q (1/2) := by
    apply separated_iff.mpr
    refine ⟨by norm_num,fun i j ij => ?_⟩
    unfold Q
    rw [dist_eq_norm,← sub_smul,norm_smul,unit_norm,mul_one,Real.norm_eq_abs]
    rcases ij.lt_or_gt with l|l
    · have k : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
      linarith [neg_le_abs ((i.val:ℝ)-j.val)]
    · have k : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val by omega)
      linarith [le_abs_self ((i.val:ℝ)-j.val)]
  exact ⟨Q,h,dimension_one h⟩

#print axioms parametrize
#print axioms attained_one
#print axioms separated_iff
#print axioms Axis.before_iff
#print axioms disjoint_iff
end FourBalls
