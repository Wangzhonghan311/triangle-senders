module
public import TriangleSenders.Sound
public import TriangleSenders.Eval
public import TriangleSenders.Represent
@[expose] public section
noncomputable section
namespace TriangleSenders.Rows
open Bits Grid Finset
open scoped Classical

variable {i k : ℕ}
theorem checkedPair (u : Has i U) (x y : J) (n : x ≠ y) (a : Has i (base x y)) :
    (∃ k < 51, Has i (red k x y)) ∧
    (∀ z w, z < w → (x ≠ z ∨ y ≠ w) → (x ≠ w ∨ y ≠ z) → Has i (base z w) →
      ∃ k < 51, ¬(Has i (red k x y) ↔ Has i (red k z w))) ∧
    ∀ z, Has i (across x y z) := by
  have ord (r s : J) (t : r < s) (e : Has i (base r s)) :
      (∃ k < 51, Has i (red k r s)) ∧
      (∀ z w, z < w → (r ≠ z ∨ s ≠ w) → Has i (base z w) →
        ∃ k < 51, ¬(Has i (red k r s) ↔ Has i (red k z w))) ∧
      ∀ z, Has i (across r s z) := by
    have h : ¬ Has i (failure r s) := by rw [tested _ _ t]; exact has_zero _
    rw [failure,has_and,has_and,and_iff_right (And.intro u e),has_or,not_or,has_or,not_or,
      has_neg u,not_not,has_choices] at h
    refine ⟨h.1.1,?_,fun z => Classical.byContradiction fun d =>
      h.2 ((has_any _ _ _).mpr ⟨z,(has_neg u _).mpr d⟩)⟩
    intro z w zw ne ed
    have k := h.1.2
    unfold collision at k
    by_contra k'
    apply k
    simp only [has_any]
    refine ⟨z,w,?_⟩
    rw [ite_eq_left ⟨zw,ne⟩,has_and,has_neg u]
    exact ⟨ed,by simpa only [has_choices,has_xor] using k'⟩
  rcases lt_or_gt_of_ne n with b|b
  · obtain ⟨h,p,q⟩ := ord x y b a
    exact ⟨h,fun z w t d _ => p z w t d,q⟩
  rw [edge_sym] at a
  obtain ⟨h,p,q⟩ := ord y x b a
  simp only [across,blue,red_sym _ y x] at h p q
  exact ⟨h,fun z w t _ d => p z w t d.symm,q⟩

theorem chooseCross (u : Has i U) {x y z : J} (r : Has i (across x y z))
    (hred : ∃ l < 51, Has i (red l x y)) :
    ∃ k < 51, Has i (blue k x y) ∧ ∃ l < 51, Has i (red l x y) ∧
      ∀ w, Has i (pivot k z w) → Has i (pivot l z w) := by
  simp only [across,has_or,has_any,has_choices,has_and] at r
  rcases r with ⟨k,hk,bk,b⟩|⟨v,⟨k,hk,bk,p⟩,l,hl,rl,q⟩
  · obtain ⟨l,hl,rl⟩ := hred
    refine ⟨k,hk,bk,l,hl,rl,?_⟩
    rw [bare,has_neg u,has_any] at b
    exact fun w pw => (b ⟨w,pw⟩).elim
  exact ⟨k,hk,bk,l,hl,rl,fun _ pw => pivot_unique u p pw ▸ q⟩

variable {V : Type} [Fintype V] {G : Graph V} {O : Finset V} {e : V → J}
def assign (O : Finset V) (e : V → J) (i k : ℕ) (x y : V) :=
  x ∈ O ∧ y ∈ O ∧ Has i (pivot k (e x) (e y))

omit [Fintype V] in
theorem blue_iff (u : Has i U) {x y : V} (ox : x ∈ O) (oy : y ∈ O) :
    Blue (assign O e i k) x y ↔ Has i (blue k (e x) (e y)) := by
  simp [Blue,assign,ox,oy,blue,red,has_neg u]

omit [Fintype V] in
theorem validScheme (u : Has i U) (h : Layout G O i e) (k : ℕ) (hk : k < 51) :
    Scheme G O (assign O e i k) := by
  have t := allSafe k hk
  constructor
  · rintro x y ⟨ox,oy,p⟩
    exact ⟨oy,(h.adj x ox y oy).mpr ((has_and _ _ _).mp p).1⟩
  · rintro x y z ⟨_,oy,p⟩ ⟨_,oz,q⟩
    exact h.inj y oy z oz (pivot_unique u p q)
  · intro x ox y oy z oz xy xz yz a b
    rw [blue_iff u ox oy,blue_iff u ox oz] at a
    rw [blue_iff u ox oy,blue_iff u oy oz] at b
    exact noMono u t h.ir _ _ _ ((h.adj _ ox _ oy).mp xy)
      ((h.adj _ ox _ oz).mp xz) ((h.adj _ oy _ oz).mp yz) a b
  · rintro x ox z oz xz b y w ⟨_,oy,p⟩ ⟨_,ow,q⟩
    rw [h.adj _ oy _ oz,h.adj _ ox _ ow]
    have ne : e x ≠ e z := fun a => G.ne xz (h.inj x ox z oz a)
    exact compatible u t _ _ ne ((h.adj _ ox _ oz).mp xz) ((blue_iff u ox oz).mp b) _ _ p q

omit [Fintype V] in
theorem rich (u : Has i U) (h : Layout G O i e) : Rich G O := by
  constructor
  · exact ⟨_,validScheme u h 0 (by decide)⟩
  · intro a oa b ob ab
    have ne : e a ≠ e b := fun v => G.ne ab (h.inj _ oa _ ob v)
    obtain ⟨k,hk,r⟩ := (checkedPair u _ _ ne ((h.adj _ oa _ ob).mp ab)).1
    refine ⟨_,validScheme u h k hk,?_⟩
    rw [blue_iff u oa ob,blue,has_neg u]
    exact not_not.mpr r
  · intro a oa b ob ab c oc d od cd neq
    have ne : e a ≠ e b := fun v => G.ne ab (h.inj _ oa _ ob v)
    have n : e c ≠ e d := fun v => G.ne cd (h.inj _ oc _ od v)
    have p := (checkedPair u _ _ ne ((h.adj _ oa _ ob).mp ab)).2.1
    have ac : e a ≠ e c ∨ e b ≠ e d := by
      by_contra! k
      exact neq (.inl ⟨h.inj _ oa _ oc k.1,h.inj _ ob _ od k.2⟩)
    have ad : e a ≠ e d ∨ e b ≠ e c := by
      by_contra! k
      exact neq (.inr ⟨h.inj _ oa _ od k.1,h.inj _ ob _ oc k.2⟩)
    have q : ∃ k < 51, ¬(Has i (red k (e a) (e b)) ↔ Has i (red k (e c) (e d))) := by
      rcases lt_or_gt_of_ne n with t|t
      · exact p _ _ t ac ad ((h.adj _ oc _ od).mp cd)
      simpa only [red_sym _ (e d) (e c)] using p _ _ t ad ac ((h.adj _ od _ oc).mp (G.sym cd))
    obtain ⟨k,hk,r⟩ := q
    refine ⟨_,validScheme u h k hk,?_⟩
    rw [blue_iff u oa ob,blue_iff u oc od,blue,blue,has_neg u,has_neg u]
    exact fun a => r (by simpa only [not_not] using not_iff_not.mpr a)
  intro a oa b ob ab z oz
  have ne : e a ≠ e b := fun v => G.ne ab (h.inj _ oa _ ob v)
  obtain ⟨r,_,p⟩ := checkedPair u _ _ ne ((h.adj _ oa _ ob).mp ab)
  obtain ⟨k,hk,bk,l,hl,rl,f⟩ := chooseCross u (p (e z)) r
  refine ⟨_,_,validScheme u h k hk,validScheme u h l hl,(blue_iff u oa ob).mpr bk,?_,?_⟩
  · rw [blue_iff u oa ob,blue,has_neg u]
    exact not_not.mpr rl
  rintro w ⟨_,ow,pw⟩
  exact ⟨oz,ow,f _ pw⟩

set_option exponentiation.threshold 16200 in
theorem catalogue (g : Graph V) : OuterLemma g := by
  intro O le
  obtain ⟨j,lt,s,l⟩ := layout g O le
  by_cases b : j = 16199
  · subst j; exact .inr (exceptional g O le l)
  have u : Has j U := by
    rw [U,has_neg ((has_full _ _).mpr lt)]
    rw [Has,Nat.testBit_two_pow,decide_eq_true_eq]; exact Ne.symm b
  exact .inl (rich u l)
end TriangleSenders.Rows
