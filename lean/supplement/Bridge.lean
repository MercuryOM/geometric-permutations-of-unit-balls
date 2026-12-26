import Semantics
noncomputable section
open FourBalls
open scoped RealInnerProductSpace
namespace Audit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {P : ι → E} {r : ℝ}
set_option maxHeartbeats 1200000

-- Direct interpretation of deleting all shared contact points from the balls.
theorem contact (h : Separated P r) (L : Axis E) :
    Admissible P r L ↔ ∀ i, ∃ t : ℝ, dist (L.atT t) (P i) ≤ r ∧
      ∀ j, i ≠ j → r < dist (L.atT t) (P j) := by
  have H := separated_iff.mp h
  constructor
  · intro a
    have u := (trans_iff H L).mpr a
    intro i
    refine ⟨L.t (P i),(u.1 i).mem,fun j ne => ?_⟩
    have diff : L.t (P j) ≠ L.t (P i) := u.2.ne ne.symm
    have sep := (sq_le_sq₀ (mul_nonneg zero_le_two H.1.le) dist_nonneg).mpr (H.2 j i ne.symm)
    rw [L.split,norm_sub_sq_real] at sep
    have z := sq_nonneg ‖L.w (P j) + L.w (P i)‖
    rw [norm_add_sq_real] at z
    rw [← sq_lt_sq₀ H.1.le dist_nonneg,L.pyth]
    linarith only [sep,z,(u.1 i).sq,sq_pos_of_ne_zero (sub_ne_zero.mpr diff)]
  · intro a
    refine ⟨fun i => ⟨_,(a i).choose_spec.1⟩,?_⟩
    rintro i j ne ⟨t,x,y⟩
    obtain ⟨s,k,hs⟩ := a i
    have m : s ∈ L.Chord r (P i) := k
    rw [x, Set.mem_singleton_iff] at m
    have b : s ∈ L.Chord r (P j) := by rw [y, Set.mem_singleton_iff]; exact m
    exact (hs j ne).not_ge b

-- Raw coordinates. No unit speed, projection, chord or tangency predicate.
def orders (P : ι → E) (r : ℝ) : Set (Set (ι → ι → Prop)) :=
  {g | ∃ (o v : E) (t : ι → ℝ), v ≠ 0 ∧ Function.Injective t ∧
    (∀ i, dist (o + t i • v) (P i) ≤ r) ∧
    g = {fun i j => t i < t j, fun i j => t j < t i}}

theorem fromPoints (h : Separated P r) (o v : E) (t : ι → ℝ) (nz : v ≠ 0)
    (inj : Function.Injective t) (hit : ∀ i, dist (o+t i • v) (P i) ≤ r) :
    ∃ L, Trans P r L ∧ ∀ i j, t i < t j ↔ L.t (P i) < L.t (P j) := by
  obtain ⟨L,w,pos,eq⟩ := parametrize o v nz
  have H := separated_iff.mp h
  have mem (i : ι) : w*t i ∈ L.Chord r (P i) := by
    change dist (L.atT _) _ ≤ _
    rw [eq]
    exact hit i
  have inc (i j : ι) (lt : t i < t j) : L.t (P i) < L.t (P j) := by
    have ne : i ≠ j := fun e => lt.ne (congrArg t e)
    have p := mul_lt_mul_of_pos_left lt pos
    rcases lt_trichotomy (L.t (P i)) (L.t (P j)) with l|e|l
    · exact l
    · have a := Axis.coincident (H.2 i j ne) e (mem i) (Axis.hit_of_mem (mem j))
      have b := Axis.coincident (H.2 j i ne.symm) e.symm (mem j) (Axis.hit_of_mem (mem i))
      exact (p.ne (a.trans (e.trans b.symm))).elim
    · exact (p.not_ge (Axis.ordered (H.2 j i ne.symm) l (mem j) (mem i))).elim
  refine ⟨L,⟨fun i => Axis.hit_of_mem (mem i),?_⟩,?_⟩
  · intro i j e
    rcases lt_trichotomy (t i) (t j) with l|eq'|l
    · exact ((inc i j l).ne e).elim
    · exact inj eq'
    · exact ((inc j i l).ne e.symm).elim
  · intro i j
    refine ⟨inc i j,fun l => ?_⟩
    rcases lt_trichotomy (t i) (t j) with lt|eq'|lt
    · exact lt
    · exact (l.ne (congrArg (L.t ∘ P) (inj eq'))).elim
    · exact (l.not_ge (inc j i lt).le).elim

theorem orders_eq (h : Separated P r) : orders P r = arrangements P r := by
  have H := separated_iff.mp h
  ext g
  rw [mem_iff H]
  constructor
  · rintro ⟨o,v,t,nz,inj,hits,rfl⟩
    obtain ⟨L,l,k⟩ := fromPoints h o v t nz inj hits
    refine ⟨L,l,?_⟩
    have e : orderOn P r L = fun i j => t i < t j :=
      funext fun i => funext fun j => propext ((exact_order H l i j).trans (k i j).symm)
    rw [e]; rfl
  · rintro ⟨L,l,rfl⟩
    have nz : L.v ≠ 0 := by intro z; have e := L.unit; rw [z,norm_zero] at e; exact zero_ne_one e
    refine ⟨L.o,L.v,L.t ∘ P,nz,l.2,fun i => (l.1 i).mem,?_⟩
    have e : orderOn P r L = fun i j => L.t (P i) < L.t (P j) :=
      funext fun i => funext fun j => propext (exact_order H l i j)
    rw [e]; rfl

theorem raw_four (Q : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (sep : ∀ i j, i ≠ j → Disjoint (interior (Metric.closedBall (Q i) 1))
      (interior (Metric.closedBall (Q j) 1))) (o v p w : EuclideanSpace ℝ (Fin 3))
    (hv : v ≠ 0) (hw : w ≠ 0) (s t : Fin 4 → ℝ)
    (a : s 0 < s 1) (b : s 1 < s 2) (c : s 2 < s 3)
    (d : t 0 < t 2) (e : t 2 < t 3) (f : t 3 < t 1)
    (hit : ∀ i, dist (o + s i • v) (Q i) ≤ 1)
    (hit' : ∀ i, dist (p + t i • w) (Q i) ≤ 1) : False := by
  have h : Separated Q 1 := ⟨zero_lt_one,sep⟩
  have si : StrictMono s := by
    intro i j ij
    fin_cases i <;> fin_cases j <;> simp at ij ⊢ <;> linarith
  have ti : StrictMono (t ∘ cycle) := by
    have z0 : cycle 0 = 0 := rfl
    have z1 : cycle 1 = 2 := rfl
    have z2 : cycle 2 = 3 := rfl
    have z3 : cycle 3 = 1 := rfl
    intro i j ij
    fin_cases i <;> fin_cases j <;> simp [z0,z1,z2,z3] at ij ⊢ <;> linarith
  obtain ⟨L,l,le⟩ := fromPoints h o v s hv si.injective hit
  have inj : Function.Injective t := by
    intro i j eq
    have k : (t ∘ cycle) (cycle.symm i) = (t ∘ cycle) (cycle.symm j) := by simpa using eq
    exact cycle.symm.injective (ti.injective k)
  obtain ⟨M,m,me⟩ := fromPoints h p w t hw inj hit'
  exact forbidden (separated_iff.mp h) (L := L) (M := M)
    ⟨l.1,fun {_ _} ij => (le _ _).mp (si ij)⟩
    ⟨fun _ => m.1 _,fun {_ _} ij => (me _ _).mp (ti ij)⟩
#print axioms contact
#print axioms orders_eq
#print axioms raw_four
end Audit

namespace Audit
open FourBalls
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {P : ι → E} {r k : ℝ}

theorem scaled (h : Separated P r) (pos : 0 < k) :
    Separated (fun i => k • P i) (k*r) ∧ orders P r = orders (fun i => k • P i) (k*r) := by
  constructor
  · apply separated_iff.mpr
    refine ⟨mul_pos pos h.1,fun i j ne => ?_⟩
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos pos,← dist_eq_norm]
    linarith [mul_le_mul_of_nonneg_left ((separated_iff.mp h).2 i j ne) pos.le]
  · ext g
    constructor
    · rintro ⟨o,v,t,nz,inj,hit,rfl⟩
      refine ⟨k • o,k • v,t,smul_ne_zero pos.ne' nz,inj,fun i => ?_,rfl⟩
      rw [smul_comm (t i) k,← smul_add,dist_eq_norm,← smul_sub,norm_smul,
        Real.norm_eq_abs,abs_of_pos pos,← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hit i) pos.le
    · rintro ⟨o,v,t,nz,inj,hit,rfl⟩
      refine ⟨k⁻¹ • o,k⁻¹ • v,t,smul_ne_zero (inv_ne_zero pos.ne') nz,inj,fun i => ?_,rfl⟩
      apply le_of_mul_le_mul_left _ pos
      rw [dist_eq_norm,show ∀ x : E, k*‖x‖ = ‖k • x‖ from fun x => by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos],smul_sub,smul_add,smul_inv_smul₀ pos.ne',
        smul_comm k (t i),smul_inv_smul₀ pos.ne',← dist_eq_norm]
      exact hit i

theorem all_radii {d n : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n) (hr : 0 < r) :
    (∀ P : Fin n → EuclideanSpace ℝ (Fin d), Separated P r →
      (orders P r).Finite ∧ (orders P r).ncard ≤ 2) ∧
    ∃ P : Fin n → EuclideanSpace ℝ (Fin d), Separated P r ∧ (orders P r).ncard = 2 := by
  constructor
  · intro P h
    rw [orders_eq h]
    exact maximum_two (by simpa using hn) h
  · obtain ⟨P,h,e⟩ := attained hd hn
    obtain ⟨sep,eq⟩ := scaled h (show 0 < 2*r by positivity)
    rw [show 2*r*(1/2) = r by ring] at sep eq
    exact ⟨_,sep,by rw [← eq,orders_eq h,e]⟩

theorem all_one (n : ℕ) (hr : 0 < r) :
    (∀ P : Fin n → EuclideanSpace ℝ (Fin 1), Separated P r → (orders P r).ncard = 1) ∧
    ∃ P : Fin n → EuclideanSpace ℝ (Fin 1), Separated P r ∧ (orders P r).ncard = 1 := by
  constructor
  · intro P h
    rw [orders_eq h]
    exact dimension_one h
  · obtain ⟨P,h,e⟩ := attained_one n
    obtain ⟨sep,eq⟩ := scaled h (show 0 < 2*r by positivity)
    rw [show 2*r*(1/2) = r by ring] at sep eq
    exact ⟨_,sep,by rw [← eq,orders_eq h,e]⟩
#print axioms scaled
#print axioms all_radii
#print axioms all_one
#check @FourBalls.conjecture_one
#check @FourBalls.maximum_two
#check @FourBalls.attained
#check @FourBalls.dimension_one
#check @Audit.raw_four
#check @Audit.all_radii
#check @Audit.all_one
end Audit
