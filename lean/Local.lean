import Enumerate
noncomputable section
open scoped RealInnerProductSpace
namespace FourBalls
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {P : ι → E} {r : ℝ} {L M N : Axis E} {a b c d : ι}
set_option maxHeartbeats 1200000

variable [DecidableEq ι]

def agree (P : ι → E) (L M : Axis E) (i j : ι) :=
  (L.t (P i) < L.t (P j) ↔ M.t (P i) < M.t (P j))

def Uniform (P : ι → E) (L M : Axis E) (S : Finset ι) :=
  ∃ p : Prop, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (agree P L M i j ↔ p)

set_option linter.unusedSimpArgs false in
theorem Inc.align (h : Inc P L a b c d) (k : Inc P M a b c d) :
    ∀ i ∈ ({a,b,c,d} : Finset ι), ∀ j ∈ ({a,b,c,d} : Finset ι), agree P L M i j := by
  have p := h.ab.trans h.bc
  have q := h.bc.trans h.cd
  have u := p.trans h.cd
  have x := k.ab.trans k.bc
  have y := k.bc.trans k.cd
  have z := x.trans k.cd
  simp only [Finset.mem_insert,Finset.mem_singleton,agree]
  intro i hi j hj
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
    simp [h.ab,h.bc,h.cd,k.ab,k.bc,k.cd,p,q,u,x,y,z,h.ab.not_gt,h.bc.not_gt,h.cd.not_gt,
      k.ab.not_gt,k.bc.not_gt,k.cd.not_gt,p.not_gt,q.not_gt,u.not_gt,x.not_gt,y.not_gt,z.not_gt]

omit [DecidableEq ι] in
theorem agree_rev (s : Trans P r M) (ij : a ≠ b) :
    agree P L M.rev a b ↔ ¬ agree P L M a b := by
  have k : M.t (P a) ≠ M.t (P b) := s.2.ne ij
  unfold agree
  rw [Axis.rev_t,Axis.rev_t,neg_lt_neg_iff]
  rcases k.lt_or_gt with h|h <;> simp [h,h.not_gt]

theorem aligned (s : Trans P r M) (h : Inc P L a b c d) (w : Way P M a b c d) :
    Uniform P L M {a,b,c,d} := by
  rcases w with k|k
  · exact ⟨True, fun i hi j hj _ => iff_true_intro (h.align k i hi j hj)⟩
  · have l : Inc P M.rev a b c d := by constructor <;> simp [k.ab,k.bc,k.cd]
    exact ⟨False,fun i hi j hj ij => iff_false_intro ((agree_rev s ij).mp (h.align l i hi j hj))⟩

theorem Way.uniform (t : Trans P r L) (s : Trans P r M) (h : Way P L a b c d)
    (w : Way P M a b c d) : Uniform P L M {a,b,c,d} := by
  rcases h with k|k
  · exact aligned s k w
  · have l : Inc P L.rev a b c d := by constructor <;> simp [k.ab,k.bc,k.cd]
    obtain ⟨p,hp⟩ := aligned s l w
    refine ⟨¬p,fun i hi j hj ij => ?_⟩
    have e := hp i hi j hj ij
    have u := agree_rev (L := M) t ij
    unfold agree at *
    tauto

def LocalTwo (P : ι → E) (L M N : Axis E) (S : Finset ι) :=
  Uniform P L M S ∨ Uniform P L N S ∨ Uniform P M N S

variable [FiniteDimensional ℝ E]
theorem sorted_two (h : Family P r) (l : Trans P r L) (m : Trans P r M) (n : Trans P r N)
    (w : Way P L a b c d) : LocalTwo P L M N {a,b,c,d} := by
  obtain ⟨K,_,k⟩ := w.orient l
  have neq (i j : Four) (lt : i < j) : (![a,b,c,d] : Four → ι) i ≠ ![a,b,c,d] j :=
    fun e => (k.list lt).ne (congrArg (K.t ∘ P) e)
  have g (T : Axis E) (t : Trans P r T) := neighbors h l t w (neq 0 1 (by decide))
    (neq 0 2 (by decide)) (neq 0 3 (by decide)) (neq 1 2 (by decide))
    (neq 1 3 (by decide)) (neq 2 3 (by decide))
  rcases g _ m with u|u|u|u <;> rcases g _ n with v|v|v|v
  · exact .inl (w.uniform l m u)
  · exact .inl (w.uniform l m u)
  · exact .inl (w.uniform l m u)
  · exact .inl (w.uniform l m u)
  · exact .inr (.inl (w.uniform l n v))
  · right; right; rw [show ({a,b,c,d} : Finset ι) = {a,b,d,c} by ext; simp; tauto]; exact u.uniform m n v
  · exact (bad h n m v u).elim
  · exact (cross h n m v u).elim
  · exact .inr (.inl (w.uniform l n v))
  · exact (bad h m n u v).elim
  · right; right; rw [show ({a,b,c,d} : Finset ι) = {a,c,b,d} by ext; simp; tauto]; exact u.uniform m n v
  · exact (bad h m n u.flip v.flip).elim
  · exact .inr (.inl (w.uniform l n v))
  · exact (cross h m n u v).elim
  · exact (bad h n m v.flip u.flip).elim
  · right; right; rw [show ({a,b,c,d} : Finset ι) = {b,a,c,d} by ext; simp; tauto]; exact u.uniform m n v

theorem local_two [Fintype ι] (size : 4 ≤ Fintype.card ι) (h : Family P r)
    (l : Trans P r L) (m : Trans P r M) (n : Trans P r N) (i j k z : ι) :
    ∃ S : Finset ι, i ∈ S ∧ j ∈ S ∧ k ∈ S ∧ z ∈ S ∧ LocalTwo P L M N S := by
  have bound : ({i,j,k,z} : Finset ι).card ≤ 4 := by
    have b₁ := Finset.card_insert_le i ({j,k,z} : Finset ι)
    have b₂ := Finset.card_insert_le j ({k,z} : Finset ι)
    have b₃ := Finset.card_insert_le k ({z} : Finset ι)
    rw [Finset.card_singleton] at b₃
    omega
  obtain ⟨S,sub,_,card⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) bound
    (by simpa using size)
  refine ⟨S,sub (by simp),sub (by simp),sub (by simp),sub (by simp),?_⟩
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := Finset.card_eq_four.mp card
  rcases enumerate l ab ac ad bc bd cd with w|w|w|w|w|w|w|w|w|w|w|w
  · exact sorted_two h l m n w
  · rw [show ({a,b,c,d} : Finset ι) = {a,b,d,c} by ext; simp; tauto]; exact sorted_two h l m n w
  · rw [show ({a,b,c,d} : Finset ι) = {a,c,b,d} by ext; simp; tauto]; exact sorted_two h l m n w
  · rw [show ({a,b,c,d} : Finset ι) = {b,a,c,d} by ext; simp; tauto]; exact sorted_two h l m n w
  · rw [show ({a,b,c,d} : Finset ι) = {a,d,c,b} by ext; simp; tauto]; exact sorted_two h l m n w
  · rw [show ({a,b,c,d} : Finset ι) = {b,a,d,c} by ext; simp; tauto]; exact sorted_two h l m n w
  · rw [show ({a,b,c,d} : Finset ι) = {b,d,a,c} by ext; simp; tauto]; exact sorted_two h l m n w
  · rw [show ({a,b,c,d} : Finset ι) = {c,b,a,d} by ext; simp; tauto]; exact sorted_two h l m n w
  · rw [show ({a,b,c,d} : Finset ι) = {a,c,d,b} by ext; simp; tauto]; exact sorted_two h l m n w
  · rw [show ({a,b,c,d} : Finset ι) = {a,d,b,c} by ext; simp; tauto]; exact sorted_two h l m n w
  · rw [show ({a,b,c,d} : Finset ι) = {c,a,b,d} by ext; simp; tauto]; exact sorted_two h l m n w
  · rw [show ({a,b,c,d} : Finset ι) = {b,c,a,d} by ext; simp; tauto]; exact sorted_two h l m n w
end FourBalls

