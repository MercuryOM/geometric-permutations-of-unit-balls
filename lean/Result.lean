import Example
noncomputable section
open scoped RealInnerProductSpace
namespace FourBalls
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {P : ι → E} {r : ℝ} {L M N : Axis E} {a b c d : ι}
set_option maxHeartbeats 1200000

def Separated (P : ι → E) (r : ℝ) := 0 < r ∧ ∀ i j, i ≠ j →
    Disjoint (interior (Metric.closedBall (P i) r)) (interior (Metric.closedBall (P j) r))

theorem separated_iff : Separated P r ↔ Family P r := by
  exact ⟨fun h => ⟨h.1,fun i j ij => (disjoint_iff h.1).mp (h.2 i j ij)⟩,
    fun h => ⟨h.1,fun i j ij => (disjoint_iff h.1).mpr (h.2 i j ij)⟩⟩

def Admissible (P : ι → E) (r : ℝ) (L : Axis E) :=
  (∀ i, (L.Chord r (P i)).Nonempty) ∧
    ∀ i j, i ≠ j → ¬ ∃ t, L.Chord r (P i) = {t} ∧ L.Chord r (P j) = {t}

def orderOn (P : ι → E) (r : ℝ) (L : Axis E) : ι → ι → Prop :=
  fun i j => L.Before r (P i) (P j)

def pairOf (f : ι → ι → Prop) : Set (ι → ι → Prop) := {f,fun i j => f j i}

def arrangements (P : ι → E) (r : ℝ) : Set (Set (ι → ι → Prop)) :=
  {g | ∃ L, Admissible P r L ∧ g = pairOf (orderOn P r L)}

theorem exact_order (h : Family P r) (l : Trans P r L) (i j : ι) :
    orderOn P r L i j ↔ L.t (P i) < L.t (P j) := by
  by_cases ij : i=j
  · subst j
    refine iff_of_false ?_ (lt_irrefl _)
    rintro ⟨_,_,s,x,hx,y,hy,lt⟩
    exact lt.not_ge (s _ hy _ hx)
  · rw [orderOn,Axis.before_iff (h.2 i j ij)]
    exact ⟨fun u => u.2.2,fun lt => ⟨l.1 i,l.1 j,lt⟩⟩

theorem pair_eq {f g : ι → ι → Prop} :
    pairOf f = pairOf g ↔ f = g ∨ f = fun i j => g j i := by
  constructor
  · intro e
    have hf : f ∈ pairOf f := by simp [pairOf]
    rw [e] at hf
    simpa [pairOf] using hf
  · rintro (rfl|rfl)
    · rfl
    · exact Set.pair_comm _ _

theorem equiv_iff (h : Family P r) (l : Trans P r L) (m : Trans P r M) :
    Equivalent P L M ↔ pairOf (orderOn P r L) = pairOf (orderOn P r M) := by
  rw [pair_eq]
  simp only [Equivalent,Same,funext_iff,eq_iff_iff,exact_order h l,exact_order h m,Axis.rev_t,neg_lt_neg_iff]

theorem mem_iff {g : Set (ι → ι → Prop)} (h : Family P r) :
    g ∈ arrangements P r ↔ ∃ L, Trans P r L ∧ g = pairOf (orderOn P r L) := by
  simp only [arrangements,Set.mem_ofPred_eq,trans_iff h,Admissible]

theorem two_cover [Fintype ι] [FiniteDimensional ℝ E] (size : 4 ≤ Fintype.card ι)
    (h : Family P r) (l : Trans P r L) (m : Trans P r M) (ne : ¬ Equivalent P L M) :
    arrangements P r = {pairOf (orderOn P r L), pairOf (orderOn P r M)} := by
  ext g
  rw [mem_iff h, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨N,n,rfl⟩
    rcases atMostTwo size h L M N l m n with e|e|e
    · exact (ne e).elim
    · exact .inl ((equiv_iff h l n).mp e).symm
    · exact .inr ((equiv_iff h m n).mp e).symm
  · rintro (rfl|rfl)
    · exact ⟨_,l,rfl⟩
    · exact ⟨_,m,rfl⟩

theorem maximum_two [Fintype ι] [FiniteDimensional ℝ E] (size : 4 ≤ Fintype.card ι)
    (sep : Separated P r) :
    (arrangements P r).Finite ∧ (arrangements P r).ncard ≤ 2 := by
  have h := separated_iff.mp sep
  by_cases ex : ∃ L, Trans P r L
  · obtain ⟨L,l⟩ := ex
    by_cases ex₂ : ∃ M, Trans P r M ∧ ¬Equivalent P L M
    · obtain ⟨M,m,ne⟩ := ex₂
      have eq := two_cover size h l m ne
      have k := Set.ncard_eq_two.mpr ⟨_,_,mt (equiv_iff h l m).mpr ne,eq⟩
      exact ⟨by rw [eq]; exact Set.toFinite _,k.le⟩
    · have eq : arrangements P r = {pairOf (orderOn P r L)} := by
        ext g
        rw [mem_iff h,Set.mem_singleton_iff]
        constructor
        · rintro ⟨M,m,rfl⟩
          exact ((equiv_iff h l m).mp (by by_contra ne; exact ex₂ ⟨M,m,ne⟩)).symm
        · exact fun e => ⟨_,l,e⟩
      rw [eq]; simp
  · have eq : arrangements P r = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro g hg
      obtain ⟨L,l,_⟩ := (mem_iff h).mp hg
      exact ex ⟨L,l⟩
    rw [eq]; simp

theorem attained {d n : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n) :
    ∃ P : Fin n → Space d, Separated P (1/2) ∧ (arrangements P (1/2)).ncard = 2 := by
  obtain ⟨P,L,M,h,l,m,ne,_⟩ := Example.two hd hn
  exact ⟨P,separated_iff.mpr h,Set.ncard_eq_two.mpr ⟨_,_,mt (equiv_iff h l m).mpr ne,
    two_cover (by simpa using hn) h l m ne⟩⟩

theorem dimension_one {Q : ι → Space 1} (sep : Separated Q r) :
    (arrangements Q r).ncard = 1 := by
  have h := separated_iff.mp sep
  obtain ⟨L,l,k⟩ := one_dim h
  apply Set.ncard_eq_one.mpr
  refine ⟨pairOf (orderOn Q r L),?_⟩
  ext g
  rw [mem_iff h,Set.mem_singleton_iff]
  constructor
  · rintro ⟨M,m,rfl⟩; exact ((equiv_iff h l m).mp (k M)).symm
  · exact fun e => ⟨L,l,e⟩

def ABCD : Four → Four → Prop := (· < ·)
def ACDB : Four → Four → Prop := fun i j => cycle.symm i < cycle.symm j

private theorem orient_order {f : ι → ι → Prop} (h : Family P r)
    (mem : pairOf f ∈ arrangements P r) :
    ∃ L, Trans P r L ∧ ∀ i j, f i j ↔ L.t (P i) < L.t (P j) := by
  obtain ⟨L,l,e⟩ := (mem_iff h).mp mem
  rcases pair_eq.mp e with rfl|rfl
  · exact ⟨_,l,exact_order h l⟩
  · exact ⟨_,l.rev,fun i j => by simp only [Axis.rev_t,neg_lt_neg_iff,exact_order h l]⟩

theorem four_balls [FiniteDimensional ℝ E] {Q : Four → E} (sep : Separated Q r) :
    ¬ (pairOf ABCD ∈ arrangements Q r ∧ pairOf ACDB ∈ arrangements Q r) := by
  rintro ⟨e,f⟩
  have h := separated_iff.mp sep
  obtain ⟨L,l,le⟩ := orient_order h e
  obtain ⟨M,m,me⟩ := orient_order h f
  apply forbidden h (L := L) (M := M)
  · exact ⟨l.1,fun {_ _} ij => (le _ _).mp ij⟩
  · refine ⟨fun _ => m.1 _,fun {i j} ij => (me (cycle i) (cycle j)).mp ?_⟩
    simpa [ACDB] using ij

theorem conjecture_one {Q : Fin 4 → EuclideanSpace ℝ (Fin 3)} (sep : Separated Q 1) :
    ¬ (pairOf ABCD ∈ arrangements Q 1 ∧ pairOf ACDB ∈ arrangements Q 1) := four_balls sep

#print axioms trans_iff
#print axioms exact_order
#print axioms equiv_iff
#print axioms four_balls
#print axioms conjecture_one
#print axioms maximum_two
#print axioms attained
#print axioms dimension_one
end FourBalls

