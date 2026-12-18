module
public import TriangleSenders.Reduce
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
namespace TriangleSenders
noncomputable section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] (G : Graph V)

/-- A link cut has at most one uncut edge. -/
def Cuts : Prop :=
  ∀ v, #(nbr G v) ≤ 7 → ∃ m : V → Prop,
    ∀ x y, G.adj v x → G.adj v y → G.adj x y → (m x ↔ m y) →
    ∀ z w, G.adj v z → G.adj v w → G.adj z w → (m z ↔ m w) →
      ((x = z ∧ y = w) ∨ (x = w ∧ y = z))

lemma orient (C : Cuts G) (v : V) (h : #(nbr G v) ≤ 7) (f : Reln V)
    (s : ∀ x y, f x y ↔ f y x) :
    ∃ m : V → Prop, ∀ x y, G.adj v x → G.adj v y → G.adj x y →
      (m x ↔ m y) → (m x ↔ f x y) → False := by
  obtain ⟨m,t⟩ := C v h
  by_cases k : ∃ x y, G.adj v x ∧ G.adj v y ∧ G.adj x y ∧ (m x ↔ m y) ∧ (m x ↔ f x y)
  · obtain ⟨x,y,vx,vy,xy,p,q⟩ := k
    refine ⟨fun i => ¬m i, ?_⟩
    intro z w vz vw zw e r
    have u : m z ↔ m w := by simpa using not_iff_not.mpr e
    rcases t x y vx vy xy p z w vz vw zw u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact iff_not_self (q.trans r.symm)
    · exact iff_not_self (p.symm.trans (q.trans ((s x y).trans r.symm)))
  exact ⟨m,fun x y a b c p q => k ⟨x,y,a,b,c,p,q⟩⟩

def deletion (v : V) : Graph {x // x ≠ v} where
  adj x y := G.adj x.1 y.1
  sym := fun _ _ h => G.sym h
  loop := fun x => G.loop x.1
  free := fun _ _ _ _ a b c => G.free a b c

def extend (v : V) (f : Reln {x // x ≠ v}) (m : V → Prop) (x y : V) : Prop :=
  if hx : x = v then m y else if hy : y = v then m x else f ⟨x,hx⟩ ⟨y,hy⟩

lemma extendOK (v : V) (f : Reln {x // x ≠ v}) (h : Valid (deletion G v) f)
    (C : Cuts G) (k : #(nbr G v) ≤ 7) : ∃ m, Valid G (extend v f m) := by
  let g := extend v f (fun _ => False)
  have sym (m : V → Prop) (x y : V) : extend v f m x y ↔ extend v f m y x := by
    by_cases hx : x = v
    · subst x; by_cases hy : y = v <;> simp [extend,hy]
    by_cases hy : y = v
    · simp [extend,hy,hx]
    simp [extend,hx,hy,h.1 ⟨x,hx⟩ ⟨y,hy⟩]
  obtain ⟨m,p⟩ := orient G C v k g (sym _)
  refine ⟨m,sym m,?_⟩
  have atv (x y : V) (vx : G.adj v x) (vy : G.adj v y) (xy : G.adj x y)
      (a : extend v f m v x ↔ extend v f m v y) (b : extend v f m v x ↔ extend v f m x y) :
      False := by
    apply p x y vx vy xy
    · simpa [extend] using a
    · simpa [g,extend,(G.ne vx).symm,(G.ne vy).symm] using b
  intro x y z xy xz yz a b
  by_cases xv : x = v
  · subst x; exact atv y z xy xz yz a b
  by_cases yv : y = v
  · subst y; exact atv x z (G.sym xy) yz xz ((sym _ _ _).trans b) ((sym _ _ _).trans a)
  by_cases zv : z = v
  · subst z; exact atv x y (G.sym xz) (G.sym yz) xy
      ((sym _ _ _).trans (a.symm.trans (b.trans (sym _ _ _)))) ((sym _ _ _).trans a.symm)
  apply h.2 ⟨x,xv⟩ ⟨y,yv⟩ ⟨z,zv⟩ xy xz yz
  · simpa [extend,xv,yv,zv] using a
  · simpa [extend,xv,yv,zv] using b

theorem assemble (O : ∀ {W : Type} [Fintype W] (g : Graph W), OuterLemma g)
    (C : ∀ {W : Type} [Fintype W] (g : Graph W), Cuts g) : Target := by
  have main (n : ℕ) : ∀ {W : Type} [Fintype W] (g : Graph W) (a b c d : W),
      Fintype.card W = n → n ≤ 18 → g.adj a b → g.adj c d → Distinct a b c d →
      Separates g a b c d := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W ft g a b c d sz hn ab cd ne
      by_contra no
      apply no
      apply fromLocal g ab cd ne (by omega) (O g)
      intro v iv
      by_contra! small
      obtain ⟨va,vb,vc,vd⟩ := iv
      let D := {x // x ≠ v}
      have lt : Fintype.card D < n := sz ▸ Fintype.card_subtype_lt (p := fun x => x ≠ v)
        (x := v) (not_not.mpr rfl)
      have nd : Distinct (⟨a,va.symm⟩ : D) ⟨b,vb.symm⟩ ⟨c,vc.symm⟩ ⟨d,vd.symm⟩ := by
        rintro (⟨x,y⟩|⟨x,y⟩)
        · exact ne (.inl ⟨congrArg Subtype.val x,congrArg Subtype.val y⟩)
        · exact ne (.inr ⟨congrArg Subtype.val x,congrArg Subtype.val y⟩)
      obtain ⟨f,hf,diff⟩ := ih _ lt (deletion g v) ⟨a,va.symm⟩ ⟨b,vb.symm⟩ ⟨c,vc.symm⟩ ⟨d,vd.symm⟩ rfl (by omega) ab cd nd
      obtain ⟨m,hm⟩ := extendOK g v f hf (C g) (by omega)
      apply no
      refine ⟨_,hm,?_⟩
      simpa [extend,va.symm,vb.symm,vc.symm,vd.symm] using diff
  intro W ft g a b c d
  constructor
  · exact main _ g a b c d rfl
  rintro ⟨ab,cd,ne,_,no⟩
  by_contra! small
  exact no (main _ g a b c d rfl (by omega) ab cd ne)
end
end TriangleSenders
