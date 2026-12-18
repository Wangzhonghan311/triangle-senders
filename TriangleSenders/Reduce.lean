module
public import TriangleSenders.Lift
@[expose] public section
namespace TriangleSenders
noncomputable section
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] (G : Graph V)

structure Rich (O : Finset V) : Prop where
  existsScheme : ∃ P, Scheme G O P
  red : ∀ a ∈ O, ∀ b ∈ O, G.adj a b → ∃ P, Scheme G O P ∧ ¬Blue P a b
  diff : ∀ a ∈ O, ∀ b ∈ O, G.adj a b → ∀ c ∈ O, ∀ d ∈ O, G.adj c d →
    Distinct a b c d → ∃ P, Scheme G O P ∧ ¬(Blue P a b ↔ Blue P c d)
  cross : ∀ a ∈ O, ∀ b ∈ O, G.adj a b → ∀ z ∈ O, ∃ P Q, Scheme G O P ∧
    Scheme G O Q ∧ Blue P a b ∧ ¬Blue Q a b ∧ (∀ w, P z w → Q z w)

def OuterLemma : Prop :=
  ∀ O : Finset V, #O ≤ 9 → Rich G O ∨ (#O = 9 ∧ Hard G O)

lemma endSeparation {a b c d : V} (_ab : G.adj a b) (ne : Distinct a b c d)
    (R : Rich G (outside G a)) : Separates G a b c d := by
  obtain ⟨P,hP⟩ := R.existsScheme
  let f := lift G a P (fun _ => False)
  let g := lift G a P (fun x => x = b)
  have e : f c d ↔ g c d := by
    by_cases ca : c = a
    · subst c
      have h : d ≠ b := fun hd => ne (.inl ⟨rfl,hd.symm⟩)
      simp [f,g,lift,h]
    by_cases da : d = a
    · subst d
      have h : c ≠ b := fun hc => ne (.inr ⟨rfl,hc.symm⟩)
      simp [f,g,lift,h,ca]
    simp [f,g,lift,ca,da]
  by_cases k : f c d
  · exact ⟨f,scheme_lift G hP _ (fun _ _ h => h.elim),fun h =>
      (show ¬f a b by simp [f,lift]) (h.mpr k)⟩
  · exact ⟨g,scheme_lift G hP _ (fun _ _ x y => x.trans y.symm),fun h =>
      k (e.mpr (h.mp (by simp [g,lift])))⟩

lemma insideSeparation {a b c d v : V} (ab : G.adj a b) (cd : G.adj c d)
    (ne : Distinct a b c d) (iv : Interior a b c d v) (mv : v ∈ misses G a b)
    (R : Rich G (outside G v)) : Separates G a b c d := by
  obtain ⟨na,nb,nc,nd⟩ := iv
  obtain ⟨xa,xb⟩ := (mem_miss G).mp mv
  have oa := (mem_out G).mpr (show a ≠ v ∧ ¬G.adj v a from ⟨na.symm,fun h => xa (G.sym h)⟩)
  have ob := (mem_out G).mpr (show b ≠ v ∧ ¬G.adj v b from ⟨nb.symm,fun h => xb (G.sym h)⟩)
  let m : V → Prop := fun _ => False
  by_contra no
  have eq (P : Reln V) (p : Scheme G (outside G v) P) : Blue P a b ↔ lift G v P m c d := by
    by_contra n
    exact no ⟨_, scheme_lift G p m (fun _ _ h => h.elim),
      fun e => n ((liftOO G P m oa ob).symm.trans e)⟩
  have cross (x y : V) (hx : G.adj v x) (oy : y ∈ outside G v)
      (s : ∀ P, lift G v P m c d ↔ lift G v P m x y) : False := by
    obtain ⟨P,Q,hp,hq,bp,bq,t⟩ := R.cross a oa b ob ab y oy
    obtain ⟨w,pw,xw⟩ := (liftHO G P m hx oy).mp ((s P).mp ((eq P hp).mp bp))
    exact bq ((eq Q hq).mpr ((s Q).mpr ((liftHO G Q m hx oy).mpr ⟨w,t w pw,xw⟩)))
  by_cases vc : G.adj v c
  · by_cases vd : G.adj v d
    · obtain ⟨P,p,n⟩ := R.red a oa b ob ab
      exact n ((eq P p).mpr (liftHH G P m vc vd))
    · exact cross c d vc ((mem_out G).mpr ⟨nd.symm,vd⟩) (fun _ => .rfl)
  have oc := (mem_out G).mpr (show c ≠ v ∧ ¬ G.adj v c from ⟨nc.symm,vc⟩)
  by_cases vd : G.adj v d
  · exact cross d c vd oc (fun P => lift_sym G v P m c d)
  have od := (mem_out G).mpr (show d ≠ v ∧ ¬ G.adj v d from ⟨nd.symm,vd⟩)
  obtain ⟨P,p,n⟩ := R.diff a oa b ob ab c oc d od cd ne
  exact n ((eq P p).trans (liftOO G P m oc od))

def DeletionBound (a b c d : V) : Prop :=
  ∀ v, Interior a b c d v → 8 ≤ #(nbr G v)

theorem fromLocal {a b c d : V} (ab : G.adj a b) (cd : G.adj c d)
    (ne : Distinct a b c d) (hn : Fintype.card V ≤ 18)
    (o : OuterLemma G) (l : DeletionBound G a b c d) : Separates G a b c d := by
  by_contra no
  apply countImpossible G a b c d ab cd hn
  constructor
  · intro p h
    have nr : ¬ Rich G (outside G p) := by
      intro R
      rcases h with rfl | rfl
      · exact no (endSeparation G ab ne R)
      · have ne' : Distinct p a c d := by
          rintro (⟨x,y⟩|⟨x,y⟩)
          · exact ne (.inr ⟨y,x⟩)
          · exact ne (.inl ⟨y,x⟩)
        obtain ⟨f,hf,k⟩ := endSeparation G (G.sym ab) ne' R
        exact no ⟨f,hf,fun e => k ((hf.1 _ _).trans e)⟩
    by_cases h9 : #(outside G p) ≤ 9
    · obtain ⟨hsize,hard⟩ := (o _ h9).resolve_left nr
      exact ⟨hsize.ge,fun _ => hard⟩
    · exact ⟨by omega,fun h => (h9 h).elim⟩
  · intro v mv iv
    have := l v iv
    have := partition G v
    rcases o (outside G v) (by omega) with r|r
    · exact (no (insideSeparation G ab cd ne iv mv r)).elim
    exact r.2
end
end TriangleSenders
