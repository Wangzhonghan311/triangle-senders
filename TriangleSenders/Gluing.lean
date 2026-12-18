module
public import TriangleSenders
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
@[expose] public section
namespace TriangleSenders
/-- Base labels 0,1,2 form the triangle, 3,4 the shared off-triangle edge.
The three other off-triangle edges are 5–6, 7–8 and 9–10.
Each row lists the images of a,b,c,d in one copy. -/
def sites (k : Fin 6) (r : Fin 4) : Fin 11 :=
  match k, r with
  | 0, 0 => 3 | 0, 1 => 4 | 0, 2 => 5 | 0, 3 => 6
  | 1, 0 => 3 | 1, 1 => 4 | 1, 2 => 7 | 1, 3 => 8
  | 2, 0 => 3 | 2, 1 => 4 | 2, 2 => 9 | 2, 3 => 10
  | 3, 0 => 5 | 3, 1 => 6 | 3, 2 => 0 | 3, 3 => 1
  | 4, 0 => 7 | 4, 1 => 8 | 4, 2 => 0 | 4, 3 => 2
  | 5, 0 => 9 | 5, 1 => 10 | 5, 2 => 1 | 5, 3 => 2

/-- Six copies with the displayed terminal identifications, fresh internal
vertices, and precisely the union of the six edge sets. -/
def Glued {V W : Type} (G : Graph V) (a b c d : V) (H : Graph W) : Prop :=
  ∃ (s : Fin 11 → W) (f : Fin 6 → V → W), Function.Injective s ∧
    (∀ k, Function.Injective (f k)) ∧
    (∀ k, f k a = s (sites k 0) ∧ f k b = s (sites k 1) ∧
      f k c = s (sites k 2) ∧ f k d = s (sites k 3)) ∧
    (∀ k x, x ≠ a → x ≠ b → x ≠ c → x ≠ d →
      (∀ t, f k x ≠ s t) ∧ ∀ l y, f k x = f l y → k = l) ∧
    (∀ x y, H.adj x y ↔ ∃ k u v, f k u = x ∧ f k v = y ∧ G.adj u v)

namespace Six
noncomputable section
open Finset
abbrev K := Fin 6
abbrev B := Fin 11
abbrev R := Fin 17
abbrev I := Fin 5
def shell (t : B) : R := ⟨t.val,by omega⟩
def core (k : K) : R := ⟨11+k.val,by omega⟩
def slot (k : K) : I → R
  | 0 => shell (sites k 0)
  | 1 => shell (sites k 1)
  | 2 => shell (sites k 2)
  | 3 => shell (sites k 3)
  | 4 => core k
def uses (k : K) (r : R) : Prop := ∃ i, slot k i = r
def near (r s : R) : Prop := (r = s → 11 ≤ r.val) ∧ ∃ k, uses k r ∧ uses k s
instance (k : K) (r : R) : Decidable (uses k r) := by unfold uses; infer_instance
instance (r s : R) : Decidable (near r s) := by unfold near; infer_instance
set_option maxHeartbeats 0 in
theorem table :
    (∀ k : K, ∀ x y : I, slot k x = slot k y → x = y) ∧
    (∀ k l : K, uses k (core l) → k = l) ∧
    (∀ k l : K, k ≠ l → ∀ x y : I, uses l (slot k x) → uses l (slot k y) →
      (x = y ∧ x ≠ 4) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
      (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)) := by
  constructor
  · decide +kernel
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
theorem localize : ∀ w x : R, near w x → ∀ y : R, near w y → near x y →
    ∀ z : R, near w z → near x z → near y z →
    ∃ k, uses k w ∧ uses k x ∧ uses k y ∧ uses k z := by decide +kernel

open scoped Classical
variable {V : Type} (a b c d : V)
def rest := {x : V // Interior a b c d x}
abbrev Space := B ⊕ (K × rest a b c d)

def emb (k : K) (x : V) : Space a b c d :=
  if xa : x = a then .inl (sites k 0) else
  if xb : x = b then .inl (sites k 1) else
  if xc : x = c then .inl (sites k 2) else
  if xd : x = d then .inl (sites k 3) else .inr (k,⟨x,xa,xb,xc,xd⟩)

def idx (x : V) : I :=
  if x = a then 0 else if x = b then 1 else if x = c then 2 else if x = d then 3 else 4
def role : Space a b c d → R
  | .inl t => shell t
  | .inr (k,_) => core k

theorem role_emb (k : K) (x : V) :
    role a b c d (emb a b c d k x) = slot k (idx a b c d x) := by
  by_cases xa : x = a
  · simp [emb,idx,xa]; rfl
  by_cases xb : x = b
  · simp only [emb,idx,dite_eq_right xa,ite_eq_right xa,dite_eq_left xb,ite_eq_left xb]; rfl
  by_cases xc : x = c
  · simp only [emb,idx,dite_eq_right xa,ite_eq_right xa,dite_eq_right xb,ite_eq_right xb,dite_eq_left xc,ite_eq_left xc]; rfl
  simp only [emb,idx,dite_eq_right xa,ite_eq_right xa,dite_eq_right xb,ite_eq_right xb,dite_eq_right xc,ite_eq_right xc]
  by_cases xd : x = d <;> simp [xd] <;> rfl

theorem identify (x : V) :
    (idx a b c d x = 0 → x = a) ∧ (idx a b c d x = 1 → x = b) ∧
    (idx a b c d x = 2 → x = c) ∧ (idx a b c d x = 3 → x = d) ∧
    (idx a b c d x = 4 → Interior a b c d x) := by
  unfold idx
  split <;> try split
  all_goals try split
  all_goals try split
  all_goals simp_all [Interior]

theorem same (x y : V) (e : idx a b c d x = idx a b c d y) (n : idx a b c d x ≠ 4) : x = y := by
  have h := identify a b c d x
  have g := identify a b c d y
  have p : ∀ i : I, i ≠ 4 → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases p _ n with r|r|r|r
  · exact (h.1 r).trans (g.1 (e.symm.trans r)).symm
  · exact (h.2.1 r).trans (g.2.1 (e.symm.trans r)).symm
  · exact (h.2.2.1 r).trans (g.2.2.1 (e.symm.trans r)).symm
  exact (h.2.2.2.1 r).trans (g.2.2.2.1 (e.symm.trans r)).symm

theorem fresh (x : V) (p : Interior a b c d x) (k : K) :
    emb a b c d k x = .inr (k,⟨x,p⟩) := by
  simp [emb,p.1,p.2.1,p.2.2.1,p.2.2.2]

theorem inj (k : K) : Function.Injective (emb a b c d k) := by
  intro x y e
  have h := congrArg (role a b c d) e
  rw [role_emb,role_emb] at h
  have eq := table.1 k _ _ h
  by_cases n : idx a b c d x = 4
  · rw [fresh a b c d _ ((identify _ _ _ _ x).2.2.2.2 n),
        fresh a b c d _ ((identify _ _ _ _ y).2.2.2.2 (eq.symm.trans n))] at e
    exact congrArg (fun p : K × rest a b c d => p.2.val) (Sum.inr.inj e)
  exact same a b c d _ _ eq n

structure Ends : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

theorem ends (h : Ends a b c d) (k : K) :
    emb a b c d k a = .inl (sites k 0) ∧ emb a b c d k b = .inl (sites k 1) ∧
    emb a b c d k c = .inl (sites k 2) ∧ emb a b c d k d = .inl (sites k 3) := by
  simp [emb,h.ab.symm,h.ac.symm,h.ad.symm,h.bc.symm,h.bd.symm,h.cd.symm]

theorem in_role (k : K) (x : V) : uses k (role a b c d (emb a b c d k x)) :=
  ⟨idx a b c d x,(role_emb a b c d k x).symm⟩

theorem covered (h : Ends a b c d) (k : K) (w : Space a b c d)
    (u : uses k (role a b c d w)) : ∃ x, emb a b c d k x = w := by
  have p := ends a b c d h k
  cases w with
  | inr v =>
    obtain ⟨l,x⟩ := v
    have e : k = l := table.2.1 _ _ u
    subst l
    exact ⟨x.val,fresh a b c d _ x.property _⟩
  | inl t =>
    obtain ⟨i,hi⟩ := u
    have s : ∀ j : I, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
    rcases s i with rfl|rfl|rfl|rfl|rfl
    · have q : sites k 0 = t := Fin.ext (congrArg (fun x : R => x.val) hi)
      exact ⟨a,by rw [p.1,q]⟩
    · have q : sites k 1 = t := Fin.ext (congrArg (fun x : R => x.val) hi)
      exact ⟨b,by rw [p.2.1,q]⟩
    · have q : sites k 2 = t := Fin.ext (congrArg (fun x : R => x.val) hi)
      exact ⟨c,by rw [p.2.2.1,q]⟩
    · have q : sites k 3 = t := Fin.ext (congrArg (fun x : R => x.val) hi)
      exact ⟨d,by rw [p.2.2.2,q]⟩
    · have q : 11 + k.val = t.val := congrArg Fin.val hi
      have lt : t.val < 11 := t.isLt
      omega

variable (G : Graph V)
def joined (x y : Space a b c d) :=
  ∃ k u v, emb a b c d k u = x ∧ emb a b c d k v = y ∧ G.adj u v

theorem no_loop (x : Space a b c d) : ¬ joined a b c d G x x := by
  rintro ⟨k,u,v,p,q,e⟩
  exact G.ne e (inj a b c d k (p.trans q.symm))

theorem on_copy (ab : G.adj a b) (cd : G.adj c d) (k : K) (x y : V)
    (t : joined a b c d G (emb a b c d k x) (emb a b c d k y)) : G.adj x y := by
  have ne : x ≠ y := fun e => no_loop a b c d G _ (e ▸ t)
  obtain ⟨l,u,v,p,q,g⟩ := t
  by_cases eq : k = l
  · subst l
    rwa [inj a b c d k p,inj a b c d k q] at g
  have m := in_role a b c d l u
  have n := in_role a b c d l v
  rw [p,role_emb] at m
  rw [q,role_emb] at n
  have hx := identify a b c d x
  have hy := identify a b c d y
  rcases table.2.2 k l eq _ _ m n with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩
  · exact (ne (same a b c d x y r s)).elim
  · rw [hx.1 r,hy.2.1 s]; exact ab
  · rw [hx.2.1 r,hy.1 s]; exact G.sym ab
  · rw [hx.2.2.1 r,hy.2.2.2.1 s]; exact cd
  rw [hx.2.2.2.1 r,hy.2.2.1 s]; exact G.sym cd

theorem near_of_joined (x y : Space a b c d) (h : joined a b c d G x y) :
    near (role a b c d x) (role a b c d y) := by
  obtain ⟨k,u,v,rfl,rfl,g⟩ := h
  refine ⟨?_,k,in_role _ _ _ _ _ _,in_role _ _ _ _ _ _⟩
  rw [role_emb,role_emb]
  intro r
  have e := table.1 _ _ _ r
  have n : idx a b c d u = 4 :=
    Classical.byContradiction (fun m => G.ne g (same _ _ _ _ _ _ e m))
  rw [n]
  change 11 ≤ 11+k.val
  omega

def unionGraph (h : Ends a b c d) (ab : G.adj a b) (cd : G.adj c d) :
    Graph (Space a b c d) where
  adj := joined a b c d G
  sym := by
    rintro _ _ ⟨k,u,v,rfl,rfl,t⟩
    exact ⟨k,v,u,rfl,rfl,G.sym t⟩
  loop := no_loop _ _ _ _ _
  free := by
    intro w x y z wx wy wz xy xz yz
    have near' := near_of_joined a b c d G
    obtain ⟨k,p,q,r,s⟩ := localize _ _ (near' _ _ wx) _ (near' _ _ wy) (near' _ _ xy)
      _ (near' _ _ wz) (near' _ _ xz) (near' _ _ yz)
    obtain ⟨W,rfl⟩ := covered a b c d h k w p
    obtain ⟨X,rfl⟩ := covered a b c d h k x q
    obtain ⟨Y,rfl⟩ := covered a b c d h k y r
    obtain ⟨Z,rfl⟩ := covered a b c d h k z s
    have t := on_copy a b c d G ab cd k
    exact G.free (t _ _ wx) (t _ _ wy) (t _ _ wz) (t _ _ xy) (t _ _ xz) (t _ _ yz)

theorem gluing (h : Ends a b c d) (ab : G.adj a b) (cd : G.adj c d) :
    Glued G a b c d (unionGraph a b c d G h ab cd) := by
  refine ⟨Sum.inl,emb a b c d,(fun _ _ t => Sum.inl.inj t),inj _ _ _ _,ends _ _ _ _ h,?_,fun _ _ => .rfl⟩
  intro k x xa xb xc xd
  have fresh' := fresh a b c d x ⟨xa,xb,xc,xd⟩ k
  constructor
  · intro t; rw [fresh']; simp
  intro l y e
  have u := in_role a b c d l y
  rw [← e,fresh'] at u
  exact (table.2.1 _ _ u).symm

theorem arrows (h : Ends a b c d) (p : Positive G a b c d) :
    ∀ f, ¬Valid (unionGraph a b c d G h p.1 p.2.1) f := by
  intro f good
  let H := unionGraph a b c d G h p.1 p.2.1
  have inc (k : K) (x y : V) (t : G.adj x y) :
      H.adj (emb a b c d k x) (emb a b c d k y) := ⟨k,x,y,rfl,rfl,t⟩
  have force (k : K) : f (.inl (sites k 0)) (.inl (sites k 1)) ↔
      f (.inl (sites k 2)) (.inl (sites k 3)) := by
    obtain ⟨u,v,w,z⟩ := ends a b c d h k
    rw [←u,←v,←w,←z]
    by_contra n
    apply p.2.2.2.2
    exact ⟨fun x y => f (emb a b c d k x) (emb a b c d k y),⟨fun _ _ => good.1 _ _,
      fun _ _ _ xy xz yz => good.2 _ _ _ (inc k _ _ xy) (inc k _ _ xz) (inc k _ _ yz)⟩,n⟩
  have edge (k : K) : H.adj (.inl (sites k 2)) (.inl (sites k 3)) := by
    obtain ⟨_,_,w,z⟩ := ends a b c d h k
    rw [←w,←z]
    exact inc k _ _ p.2.1
  have u := (force 0).trans (force 3)
  have v := (force 1).trans (force 4)
  have w := (force 2).trans (force 5)
  exact good.2 (.inl 0) (.inl 1) (.inl 2) (edge 3) (edge 4) (edge 5)
    (u.symm.trans v) (u.symm.trans w)

variable [Fintype V]
instance restFinite : Fintype (rest a b c d) := by unfold rest; infer_instance

theorem size (h : Ends a b c d) :
    Fintype.card (Space a b c d) = 11 + 6 * (Fintype.card V - 4) := by
  have eq : univ.filter (Interior a b c d) = univ \ ({a,b,c,d} : Finset V) := by
    ext x
    simp [Interior]
  have n : #({a,b,c,d} : Finset V) = 4 := by
    simp [h.ab,h.ac,h.ad,h.bc,h.bd,h.cd]
  have decr : Fintype.card (rest a b c d) = Fintype.card V - 4 := by
    unfold rest
    rw [Fintype.card_subtype,eq]
    have q := card_sdiff_add_card_eq_card (subset_univ ({a,b,c,d} : Finset V))
    rw [n,card_univ] at q
    omega
  rw [Fintype.card_sum,Fintype.card_prod,decr,Fintype.card_fin,Fintype.card_fin]
end
end Six
end TriangleSenders
