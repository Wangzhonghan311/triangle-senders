module
public import TriangleSenders.Count
@[expose] public section
namespace TriangleSenders
noncomputable section
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] (G : Graph V)
abbrev Reln (V : Type*) := V → V → Prop
def Blue (P : Reln V) (x y : V) := ¬P x y ∧ ¬P y x
def Cross (P : Reln V) (h x : V) := ∃ y, P x y ∧ G.adj h y

/-- An oriented selection of the red outer edges. -/
structure Scheme (O : Finset V) (P : Reln V) : Prop where
  edge : ∀ ⦃x y⦄, P x y → y ∈ O ∧ G.adj x y
  unique : ∀ ⦃x y z⦄, P x y → P x z → y = z
  outer : ∀ x ∈ O, ∀ y ∈ O, ∀ z ∈ O, G.adj x y → G.adj x z → G.adj y z →
    (Blue P x y ↔ Blue P x z) → (Blue P x y ↔ Blue P y z) → False
  compatible : ∀ x ∈ O, ∀ z ∈ O, G.adj x z → Blue P x z →
    ∀ y w, P x y → P z w → G.adj y z ∨ G.adj x w

def lift (v : V) (P : Reln V) (mark : V → Prop) (x y : V) : Prop :=
  if x = v then mark y else if y = v then mark x else
  if G.adj v x then (if G.adj v y then True else Cross G P x y)
  else if G.adj v y then Cross G P y x else Blue P x y

omit [Fintype V] in
lemma lift_sym (v : V) (P : Reln V) (mark : V → Prop) (x y : V) :
    lift G v P mark x y ↔ lift G v P mark y x := by
  unfold lift
  by_cases hx : x = v
  · subst x; by_cases hy : y = v <;> simp [hy]
  by_cases hy : y = v
  · simp [hy,hx]
  simp [hx,hy,Blue]
  by_cases a : G.adj v x <;> by_cases b : G.adj v y <;> simp [a,b,and_comm]

omit [Fintype V] in
lemma Graph.ne {x y : V} (h : G.adj x y) : x ≠ y := by
  rintro rfl; exact G.loop _ h

omit [Fintype V] in
lemma liftHH {v x y : V} (P : Reln V) (m : V → Prop)
    (hx : G.adj v x) (hy : G.adj v y) : lift G v P m x y := by
  simp [lift,(G.ne hx).symm,(G.ne hy).symm,hx,hy]
lemma liftHO {v x y : V} (P : Reln V) (m : V → Prop)
    (hx : G.adj v x) (hy : y ∈ outside G v) :
    lift G v P m x y ↔ Cross G P x y := by
  obtain ⟨n,a⟩ := (mem_out G).mp hy
  simp [lift,(G.ne hx).symm,n,hx,a]
lemma liftOO {v x y : V} (P : Reln V) (m : V → Prop)
    (hx : x ∈ outside G v) (hy : y ∈ outside G v) :
    lift G v P m x y ↔ Blue P x y := by
  obtain ⟨n,a⟩ := (mem_out G).mp hy
  obtain ⟨l,b⟩ := (mem_out G).mp hx
  simp [lift,n,a,l,b]

lemma valid_of_parts (v : V) (f : Reln V) (s : ∀ x y, f x y ↔ f y x)
    (spoke : ∀ x y, G.adj v x → G.adj v y → G.adj x y →
      (f v x ↔ f v y) → (f v x ↔ f x y) → False)
    (hho : ∀ x y z, G.adj v x → G.adj v y → z ∈ outside G v →
      G.adj x y → G.adj x z → G.adj y z → (f x y ↔ f x z) → (f x y ↔ f y z) → False)
    (hoo : ∀ x y z, G.adj v x → y ∈ outside G v → z ∈ outside G v →
      G.adj x y → G.adj x z → G.adj y z → (f x y ↔ f x z) → (f x y ↔ f y z) → False)
    (ooo : ∀ x ∈ outside G v, ∀ y ∈ outside G v, ∀ z ∈ outside G v,
      G.adj x y → G.adj x z → G.adj y z → (f x y ↔ f x z) → (f x y ↔ f y z) → False) :
    Valid G f := by
  refine ⟨s, ?_⟩
  intro x y z xy xz yz p q
  have r := p.symm.trans q
  by_cases xv : x = v
  · subst x; exact spoke y z xy xz yz p q
  by_cases yv : y = v
  · subst y; exact spoke x z (G.sym xy) yz xz ((s _ _).trans q) ((s _ _).trans p)
  by_cases zv : z = v
  · subst z; exact spoke x y (G.sym xz) (G.sym yz) xy
      ((s _ _).trans (r.trans (s _ _))) ((s _ _).trans p.symm)
  have hx : G.adj v x ∨ x ∈ outside G v := or_iff_not_imp_left.mpr fun n => (mem_out G).mpr ⟨xv,n⟩
  have hy : G.adj v y ∨ y ∈ outside G v := or_iff_not_imp_left.mpr fun n => (mem_out G).mpr ⟨yv,n⟩
  have hz : G.adj v z ∨ z ∈ outside G v := or_iff_not_imp_left.mpr fun n => (mem_out G).mpr ⟨zv,n⟩
  rcases hx with a|a <;> rcases hy with b|b <;> rcases hz with c|c
  · exact G.free a b c xy xz yz
  · exact hho x y z a b c xy xz yz p q
  · exact hho x z y a c b xz xy (G.sym yz) p.symm (r.trans (s _ _))
  · exact hoo x y z a b c xy xz yz p q
  · exact hho y z x b c a yz (G.sym xy) (G.sym xz) (q.symm.trans (s _ _)) (r.symm.trans (s _ _))
  · exact hoo y x z b a c (G.sym xy) yz xz ((s _ _).trans q) ((s _ _).trans p)
  · exact hoo z x y c a b (G.sym xz) (G.sym yz) xy
      ((s _ _).trans (r.trans (s _ _))) ((s _ _).trans p.symm)
  · exact ooo x a y b z c xy xz yz p q

theorem scheme_lift {v : V} {P : Reln V} (h : Scheme G (outside G v) P)
    (m : V → Prop) (single : ∀ x y, m x → m y → x = y) :
    Valid G (lift G v P m) := by
  apply valid_of_parts G v _ (lift_sym G v P m)
  · intro x y vx vy xy p q
    have f := q.mpr (liftHH G P m vx vy)
    have g := p.mp f
    simp only [lift, ite_true] at f g
    exact G.ne xy (single x y f g)
  · intro x y z vx vy oz xy xz yz p q
    have e := liftHH G P m vx vy
    obtain ⟨u,pu,xu⟩ := (liftHO G P m vx oz).mp (p.mp e)
    obtain ⟨w,pw,yw⟩ := (liftHO G P m vy oz).mp (q.mp e)
    have := h.unique pu pw
    subst w
    exact G.free xy xz xu yz yw (h.edge pu).2
  · intro x y z vx oy oz xy xz yz p q
    rw [liftHO G P m vx oy,liftHO G P m vx oz] at p
    rw [liftHO G P m vx oy,liftOO G P m oy oz] at q
    have b : Blue P y z := by
      constructor
      · intro u
        exact (q.mp ⟨z,u,xz⟩).1 u
      · intro u
        exact (q.mp (p.mpr ⟨y,u,xy⟩)).2 u
    obtain ⟨u,pu,xu⟩ := q.mpr b
    obtain ⟨w,pw,xw⟩ := p.mp (q.mpr b)
    rcases h.compatible y oy z oz yz b u w pu pw with uz|yw
    · exact G.free xy xu xz (h.edge pu).2 yz uz
    · exact G.free xy xz xw yz yw (h.edge pw).2
  · intro x ox y oy z oz xy xz yz p q
    rw [liftOO G P m ox oy, liftOO G P m ox oz] at p
    rw [liftOO G P m ox oy, liftOO G P m oy oz] at q
    exact h.outer x ox y oy z oz xy xz yz p q
end
end TriangleSenders
