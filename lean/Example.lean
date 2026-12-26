import Global
noncomputable section
open scoped RealInnerProductSpace
namespace FourBalls
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 700000
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def unit {d : ℕ} (i : Fin d) : Space d := EuclideanSpace.single i 1

theorem coordinate {d : ℕ} (i : Fin d) (x : Space d) : ⟪unit i,x⟫ = x i := by
  simp [unit,EuclideanSpace.inner_single_left]

theorem coord {d : ℕ} (i j : Fin d) : unit i j = if j=i then 1 else 0 := by
  simp [unit,PiLp.single_apply]

theorem unit_norm {d : ℕ} (i : Fin d) : ‖unit i‖ = 1 := by
  have h := coordinate i (unit i)
  rw [coord,ite_eq_left rfl,real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (unit i)]

namespace Example
variable {n : ℕ}
def x (i : Fin n) : ℝ := ((i.val - 1 : ℕ) : ℝ)
def y (i : Fin n) : ℝ := if i.val=0 then -1/2 else if i.val=1 then 1/2 else 0
def pts (e f : E) (i : Fin n) := x i • e + y i • f

private theorem gapx {i j : Fin n} (lt : i < j) (hj : 2 ≤ j.val) : x i + 1 ≤ x j := by
  unfold x
  exact_mod_cast (show i.val-1+1 ≤ j.val-1 by omega)

private theorem sep {i j : Fin n} (lt : i < j) : 1 ≤ (x i-x j)^2+(y i-y j)^2 := by
  by_cases hj : 2 ≤ j.val
  · nlinarith [gapx lt hj,sq_nonneg (y i-y j)]
  · have a : i.val=0 := by omega
    have b : j.val=1 := by omega
    norm_num [x,y,a,b]

variable {e f : E}
theorem family (he : ‖e‖=1) (hf : ‖f‖=1) (ef : ⟪e,f⟫=0) :
    Family (pts (n := n) e f) (1/2) := by
  refine ⟨by norm_num,fun i j ne => ?_⟩
  have k : 1 ≤ (x i-x j)^2+(y i-y j)^2 := by
    rcases ne.lt_or_gt with l|g
    · exact sep l
    · linarith [sep g]
  apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 2*(1/2)) dist_nonneg).mp
  rw [dist_eq_norm,show pts e f i - pts e f j = (x i-x j) • e+(y i-y j) • f by unfold pts; module,
    norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ef,norm_smul,norm_smul,he,hf,mul_one,
    mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  linarith

def score (s : ℝ) (i : Fin n) := x i+s*y i

theorem score_inj {s : ℝ} (sn : s ≠ 0) (sm : |s| < 1) : Function.Injective (score (n := n) s) := by
  have distinct (i j : Fin n) (ij : i < j) : score s i ≠ score s j := by
    unfold score y
    by_cases h : 2 ≤ j.val
    · rw [ite_eq_right (show j.val ≠ 0 by omega),ite_eq_right (show j.val ≠ 1 by omega)]
      split_ifs <;> linarith [gapx ij h,(abs_lt.mp sm).1,(abs_lt.mp sm).2]
    · have a : i.val=0 := by omega
      have b : j.val=1 := by omega
      norm_num [x,a,b]; intro h; apply sn; linarith
  intro i j eq
  rcases lt_trichotomy i j with lt|eq'|gt
  · exact (distinct i j lt eq).elim
  · exact eq'
  · exact (distinct j i gt eq.symm).elim

theorem line (he : ‖e‖=1) (hf : ‖f‖=1) (ef : ⟪e,f⟫=0)
    {s : ℝ} (sn : s ≠ 0) (sm : |s| < 1) (tiny : n*|s| < 1/2) :
    ∃ L, Trans (pts (n := n) e f) (1/2) L ∧
      (∀ i : Fin n, ‖L.w (pts e f i)‖ < 1/2) ∧
      ∀ i j : Fin n, L.t (pts e f i) < L.t (pts e f j) ↔ score s i < score s j := by
  let v := e+s • f
  have dot : ⟪v,e⟫ = 1 := by
    unfold v; rw [inner_add_left,real_inner_smul_left,real_inner_comm e f,ef,real_inner_self_eq_norm_sq,he]; ring
  have dot' : ⟪v,f⟫ = s := by
    unfold v; rw [inner_add_left,real_inner_smul_left,ef,real_inner_self_eq_norm_sq,hf]; ring
  have vp : 0 < ‖v‖ := norm_pos_iff.mpr (by intro h; rw [h,inner_zero_left] at dot; norm_num at dot)
  let L : Axis E := ⟨0,‖v‖⁻¹ • v,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr vp),inv_mul_cancel₀ vp.ne']⟩
  have proj (i : Fin n) : L.t (pts e f i) = ‖v‖⁻¹ * score s i := by
    change ⟪‖v‖⁻¹ • v, x i • e + y i • f - 0⟫ = _
    rw [sub_zero,real_inner_smul_left,inner_add_right,real_inner_smul_right,real_inner_smul_right,dot,dot']
    unfold score; ring
  have hits (i : Fin n) : ‖L.w (pts e f i)‖ < 1/2 := by
    have k := L.pyth (pts e f i) (x i*‖v‖)
    rw [show L.atT (x i*‖v‖) = x i • v by
      change (0:E)+(x i*‖v‖) • ‖v‖⁻¹ • v = _
      rw [zero_add,smul_smul,mul_assoc,mul_inv_cancel₀ vp.ne',mul_one],
      dist_comm,dist_eq_norm,show pts e f i-x i • v = (y i-x i*s) • f by unfold pts v; module,
      norm_smul,hf,mul_one,Real.norm_eq_abs,sq_abs,proj] at k
    by_cases hi : 2 ≤ i.val
    · have yi : y i = 0 := by simp [y,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega]
      have xi : 0 ≤ x i := by unfold x; positivity
      have xn : x i ≤ n := by unfold x; exact_mod_cast (show i.val-1 ≤ n by omega)
      have m : |x i*s| < 1/2 := by
        rw [abs_mul,abs_of_nonneg xi]
        exact (mul_le_mul_of_nonneg_right xn (abs_nonneg _)).trans_lt tiny
      rw [yi,zero_sub,neg_sq] at k
      nlinarith only [k,sq_nonneg (‖v‖⁻¹*score s i-x i*‖v‖),m,abs_nonneg (x i*s),sq_abs (x i*s)]
    · have xi : x i = 0 := by simp [x,show i.val-1=0 by omega]
      have yi : (y i)^2 = (1/2:ℝ)^2 := by
        rcases (show i.val=0 ∨ i.val=1 by omega) with l|l <;> norm_num [y,l]
      have ny : y i ≠ 0 := by intro z; rw [z] at yi; norm_num at yi
      unfold score at k
      rw [xi,zero_mul,sub_zero,yi,zero_add,zero_mul,sub_zero] at k
      nlinarith only [k,sq_pos_of_ne_zero (mul_ne_zero (inv_ne_zero vp.ne') (mul_ne_zero sn ny))]
  refine ⟨L,⟨fun i => (hits i).le,?_⟩,hits,fun i j => ?_⟩
  · intro i j eq
    simp only [Function.comp_apply,proj] at eq
    exact score_inj sn sm (mul_left_cancel₀ (inv_ne_zero vp.ne') eq)
  · rw [proj,proj,mul_lt_mul_iff_right₀ (inv_pos.mpr vp)]


theorem two {d n : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n) :
    ∃ (P : Fin n → Space d) (L M : Axis (Space d)), Family P (1/2) ∧
      Trans P (1/2) L ∧ Trans P (1/2) M ∧ ¬Equivalent P L M ∧
      ∀ i, ‖L.w (P i)‖ < 1/2 ∧ ‖M.w (P i)‖ < 1/2 := by
  let e : Fin d := ⟨0,by omega⟩
  let f : Fin d := ⟨1,by omega⟩
  have ef : ⟪unit e,unit f⟫ = 0 := by
    rw [coordinate,coord,ite_eq_right (by unfold e f; simp)]
  let m : ℝ := 1/(4*n)
  have nn : (4:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have mp : 0 < m := by unfold m; positivity
  have ms : |m| < 1 := by rw [abs_of_pos mp]; unfold m; rw [div_lt_iff₀ (by positivity)]; linarith
  have tiny : n*|m| < 1/2 := by
    rw [abs_of_pos mp]; unfold m; field_simp; linarith
  obtain ⟨L,l,hl,pl⟩ := line (unit_norm e) (unit_norm f) ef mp.ne' ms tiny
  obtain ⟨M,k,hk,pk⟩ := line (n := n) (unit_norm e) (unit_norm f) ef
    (neg_ne_zero.mpr mp.ne') (by rw [abs_neg]; exact ms) (by rw [abs_neg]; exact tiny)
  refine ⟨_,_,_,family (unit_norm e) (unit_norm f) ef,l,k,?_,fun i => ⟨hl i,hk i⟩⟩
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  intro eq
  rcases eq with s|s
  · have u := s a b
    rw [pl,pk] at u
    norm_num [score,x,y,a,b] at u
    exact (not_lt.mpr (by linarith)) (u.mp (by linarith))
  · have u := s a c
    rw [Axis.rev_t,Axis.rev_t,neg_lt_neg_iff,pl,pk] at u
    norm_num [score,x,y,a,c] at u
    have h := (abs_lt.mp ms).2
    exact (not_lt.mpr (by linarith)) (u.mp (by linarith))
end Example

theorem one_dim {ι : Type} {P : ι → Space 1} {r : ℝ} (h : Family P r) :
    ∃ L, Trans P r L ∧ ∀ M, Equivalent P L M := by
  let L : Axis (Space 1) := ⟨0,unit 0,unit_norm _⟩
  have axis (p : Space 1) : p = p 0 • unit 0 := by
    apply PiLp.ext
    intro i
    have eq : i = 0 := Subsingleton.elim _ _
    simp [eq,PiLp.smul_apply,coord]
  have t (p : Space 1) : L.t p = p 0 := by
    change ⟪unit 0,p-0⟫ = _
    rw [sub_zero,coordinate]
  refine ⟨L,⟨fun i => ?_,?_⟩,fun M => ?_⟩
  · unfold Axis.Hit Axis.w Axis.atT
    rw [t]; change ‖P i-((0:Space 1)+P i 0 • unit 0)‖ ≤ _
    rw [zero_add,← axis,sub_self,norm_zero]; exact h.1.le
  · intro i j e
    simp only [Function.comp_apply,t] at e
    have eq : P i = P j := by rw [axis (P i),e,← axis]
    by_contra ij
    have k := h.2 i j ij
    rw [eq,dist_self] at k
    linarith [h.1]
  · have z : M.v 0 ≠ 0 := by
      intro z
      have k := M.unit
      rw [axis M.v,z,zero_smul,norm_zero] at k
      norm_num at k
    have rel (i j : ι) : M.t (P j)-M.t (P i) = M.v 0*(L.t (P j)-L.t (P i)) := by
      rw [L.sub_t,M.sub_t]; nth_rw 1 [axis M.v]; rw [real_inner_smul_left]
    rcases z.lt_or_gt with neg|pos
    · right
      intro i j
      rw [Axis.rev_t,Axis.rev_t,neg_lt_neg_iff,← sub_pos,← sub_pos (b := M.t (P j)),rel]
      constructor
      · intro lt; exact mul_pos_of_neg_of_neg neg (by linarith)
      · intro k; by_contra! le
        exact k.not_ge (mul_nonpos_of_nonpos_of_nonneg neg.le (by linarith))
    · left
      intro i j
      rw [← sub_pos,← sub_pos (b := M.t (P i)),rel,mul_pos_iff_of_pos_left pos]

#print axioms Example.two
#print axioms one_dim
end FourBalls
