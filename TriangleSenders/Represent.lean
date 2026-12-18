module
public import TriangleSenders.Cover
public import TriangleSenders.Pad
@[expose] public section
noncomputable section
namespace TriangleSenders
open Bits Grid Finset
open scoped Classical
variable {V : Type} [Fintype V] (G : Graph V) (O : Finset V)

/-- A labelling into the catalogue, with all unused labels isolated. -/
structure Layout (i : ℕ) (e : V → J) : Prop where
  inj : ∀ x ∈ O, ∀ y ∈ O, e x = e y → x = y
  adj : ∀ x ∈ O, ∀ y ∈ O, G.adj x y ↔ Has i (base (e x) (e y))
  hit : ∀ x y, Has i (base x y) → ∃ a ∈ O, e a = x
  ir : ∀ x, ¬ Has i (base x x)

omit [Fintype V] in
theorem layout (le : #O ≤ 9) : ∃ i < 103164, ∃ e, Layout G O i e := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥O ≤ Fintype.card J by rw [Fintype.card_coe,Fintype.card_fin]; exact le)
  let A : Graph J := {
    adj := pad G f
    sym := fun _ _ => pad_sym G f
    loop := fun _ h => pad_ne G f h rfl
    free := by
      rintro _ _ _ _ ⟨a,b,rfl,rfl,ab⟩ ⟨c,d,ca,rfl,cd⟩ ⟨e,g,ea,rfl,eg⟩ bd bg dg
      rw [f.injective ca] at cd
      rw [f.injective ea] at eg
      exact G.free ab cd eg ((pad_iff _ _ _ _).mp bd) ((pad_iff _ _ _ _).mp bg)
        ((pad_iff _ _ _ _).mp dg) }
  obtain ⟨i,hi,p,eq⟩ := exhaustive A
  let e (x : V) := if h : x ∈ O then p (f ⟨x,h⟩) else 0
  refine ⟨i,hi,e,?_⟩
  constructor
  · intro x hx y hy t
    simp only [e,dite_eq_left hx,dite_eq_left hy] at t
    exact congrArg Subtype.val (f.injective (p.injective t))
  · intro x hx y hy
    simp only [e,dite_eq_left hx,dite_eq_left hy]
    exact (pad_iff G f ⟨x,hx⟩ ⟨y,hy⟩).symm.trans (eq _ _)
  · intro x y a
    obtain ⟨z,rfl⟩ := p.surjective x
    obtain ⟨w,rfl⟩ := p.surjective y
    obtain ⟨r,s,rr,_,_⟩ := (eq _ _).mpr a
    exact ⟨r,r.2,by simp only [e,dite_eq_left r.2,rr]⟩
  intro x t
  obtain ⟨z,rfl⟩ := p.surjective x
  exact A.loop z ((eq _ _).mpr t)

abbrev E (x y : J) := Has 16199 (base x y)
set_option maxHeartbeats 0
theorem exceptionalFacts :
    (∀ x, ∃ y, E x y) ∧
    (∀ x y, E x y → ∀ z, E x z ∨ E y z) ∧
    (∀ x y, E x y → ∃ z w, z ≠ w ∧ E x z ∧ E y z ∧ E x w ∧ E y w) ∧
    (∀ j : Fin 3, ∃ x y z : J, E x y ∧ E x z ∧ E y z ∧
      x.val % 3 = j.val ∧ y.val % 3 = j.val ∧ z.val % 3 = j.val) := by decide +kernel

theorem exceptional {e : V → J} (le : #O ≤ 9) (h : Layout G O 16199 e) :
    #O = 9 ∧ Hard G O := by
  obtain ⟨s,d,c,t⟩ := exceptionalFacts
  have sur (x : J) : ∃ a ∈ O, e a = x := by
    obtain ⟨y,r⟩ := s x
    exact h.hit _ _ r
  choose a ha ea using sur
  have inj : Function.Injective a := fun x y eq => by rw [←ea x,eq,ea]
  have edge (x y : J) (g : E x y) : G.adj (a x) (a y) :=
    (h.adj _ (ha x) _ (ha y)).mpr (by rw [ea,ea]; exact g)
  have low : 9 ≤ #O := by
    have r := Fintype.card_le_of_injective (fun x => (⟨a x,ha x⟩ : O))
      (fun _ _ u => inj (congrArg Subtype.val u))
    rw [Fintype.card_coe,Fintype.card_fin] at r; exact r
  refine ⟨Nat.le_antisymm le low,?_⟩
  constructor
  · intro p
    have miss (j : Fin 3) : ∃ x : J, x.val % 3 = j.val ∧ ¬G.adj p (a x) := by
      obtain ⟨x,y,z,xy,xz,yz,u,v,w⟩ := t j
      by_cases b : G.adj p (a x)
      · by_cases q : G.adj p (a y)
        · exact ⟨z,w,fun r => G.free b q r (edge _ _ xy) (edge _ _ xz) (edge _ _ yz)⟩
        exact ⟨y,v,q⟩
      exact ⟨x,u,b⟩
    choose m hm km using miss
    have im : Function.Injective m := fun x y u => Fin.ext (by rw [←hm x,u,hm])
    let F (j : Fin 3) : ↥(O \ nbr G p) :=
      ⟨a (m j), mem_sdiff.mpr ⟨ha _,fun b => km _ ((mem_nbr G).mp b)⟩⟩
    have r := Fintype.card_le_of_injective F (fun _ _ u => im (inj (congrArg Subtype.val u)))
    rw [Fintype.card_coe,Fintype.card_fin] at r; exact r
  · intro x hx y hy xy z hz
    rw [h.adj _ hx _ hz,h.adj _ hy _ hz]
    exact d _ _ ((h.adj _ hx _ hy).mp xy) _
  intro x hx y hy xy
  obtain ⟨z,w,n,xz,yz,xw,yw⟩ := c _ _ ((h.adj _ hx _ hy).mp xy)
  have az : a z ∈ common G x y := by
    rw [mem_common,h.adj _ hx _ (ha _),h.adj _ hy _ (ha _),ea]
    exact ⟨xz,yz⟩
  have aw : a w ∈ common G x y := by
    rw [mem_common,h.adj _ hx _ (ha _),h.adj _ hy _ (ha _),ea]
    exact ⟨xw,yw⟩
  exact one_lt_card.mpr ⟨_,az,_,aw,fun eq => n (inj eq)⟩
end TriangleSenders
