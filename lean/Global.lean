import Local
noncomputable section
open scoped RealInnerProductSpace
namespace FourBalls
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {P : ι → E} {r : ℝ} {L M N : Axis E} {a b c d : ι}
set_option maxHeartbeats 1200000

theorem eqv_of_uniform (s : Trans P r M) {p : Prop}
    (h : ∀ i j, i ≠ j → (agree P L M i j ↔ p)) : Equivalent P L M := by
  classical
  by_cases hp : p
  · left; intro i j; by_cases ij : i=j
    · simp [ij]
    exact (h i j ij).mpr hp
  · right; intro i j; by_cases ij : i=j
    · simp [ij]
    exact (agree_rev s ij).mpr (mt (h i j ij).mp hp)

theorem anchor (l : Trans P r L) (m : Trans P r M) (ne : ¬Equivalent P L M) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ agree P L M a b ∧ ¬ agree P L M a c := by
  classical
  by_contra! bad
  have sym (i j : ι) (ij : i ≠ j) : agree P L M i j → agree P L M j i := by
    have x : L.t (P i) ≠ L.t (P j) := l.2.ne ij
    have y : M.t (P i) ≠ M.t (P j) := m.2.ne ij
    unfold agree
    rcases x.lt_or_gt with x|x <;> rcases y.lt_or_gt with y|y <;> simp [x,y,x.not_gt,y.not_gt]
  by_cases e : ∃ a b, a ≠ b ∧ agree P L M a b
  · obtain ⟨a,b,ab,ok⟩ := e
    apply ne
    apply eqv_of_uniform (p := True) m
    intro i j ij
    apply iff_true_intro
    by_cases ai : a=i
    · subst i; exact bad a b j ab ij ok
    exact bad i a j (Ne.symm ai) ij (sym a i ai (bad a b i ab ai ok))
  · exact ne (eqv_of_uniform (p := False) m (fun i j ij => iff_false_intro fun h => e ⟨i,j,ij,h⟩))

theorem relate (P : ι → E) (L M N : Axis E) (i j : ι) :
    agree P M N i j ↔ (agree P L M i j ↔ agree P L N i j) := by
  unfold agree; tauto

variable [Fintype ι] [FiniteDimensional ℝ E]

theorem propagate (size : 4 ≤ Fintype.card ι) (h : Family P r)
    (l : Trans P r L) (m : Trans P r M) (n : Trans P r N)
    (ab : a ≠ b) (ac : a ≠ c) (yes : agree P L M a b) (no : ¬agree P L M a c)
    (matchN : agree P L N a b ↔ agree P L N a c) :
    Equivalent P L N := by
  classical
  have step (i j k : ι) (ai : a ≠ i) (aj : a ≠ j)
      (hi : agree P L M a i) (hj : ¬agree P L M a j)
      (eq : agree P L N a i ↔ agree P L N a j) :
      ∀ x ∈ ({a,i,j,k} : Finset ι), ∀ y ∈ ({a,i,j,k} : Finset ι),
        x ≠ y → (agree P L N x y ↔ agree P L N a i) := by
    obtain ⟨S,ha,si,sj,sk,w⟩ := local_two size h l m n a i j k
    have sub : ({a,i,j,k} : Finset ι) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> assumption
    rcases w with ⟨p,hp⟩|⟨p,hp⟩|⟨p,hp⟩
    · exact (hj ((hp a ha j sj aj).mpr ((hp a ha i si ai).mp hi))).elim
    · exact fun x hx y hy xy => (hp x (sub hx) y (sub hy) xy).trans (hp a ha i si ai).symm
    · have e := (hp a ha i si ai).trans (hp a ha j sj aj).symm
      rw [relate P L M N,relate P L M N a j] at e
      tauto
  apply eqv_of_uniform (p := agree P L N a b) n
  intro x y xy
  have k := step b c x ab ac yes no matchN
  by_cases ax : a=x
  · subst x
    exact step b c y ab ac yes no matchN _ (by simp) _ (by simp) xy
  have hx := k a (by simp) x (by simp) ax
  by_cases same : agree P L M a x
  · exact (step x c y ax ac same no (hx.trans matchN) x (by simp) y (by simp) xy).trans hx
  · exact step b x y ab ax yes same hx.symm x (by simp) y (by simp) xy

theorem atMostTwo (size : 4 ≤ Fintype.card ι) (h : Family P r) : AtMostTwo P r := by
  intro L M N l m n
  by_cases eq : Equivalent P L M
  · exact .inl eq
  obtain ⟨a,b,c,ab,ac,yes,no⟩ := anchor l m eq
  by_cases k : agree P L N a b ↔ agree P L N a c
  · exact .inr (.inl (propagate size h l m n ab ac yes no k))
  right; right
  apply propagate size h m l n ab ac (Iff.symm yes) (fun e => no (Iff.symm e))
  rw [relate P L M N,relate P L M N a c]
  tauto

#print axioms atMostTwo
end FourBalls
