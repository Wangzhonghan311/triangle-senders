module
public import TriangleSenders.Definitions

/-! Counting argument replacing the case analysis over terminal positions.
The two input lemmas concern only centres and explicit outer graph data.
-/
@[expose] public section
namespace TriangleSenders
noncomputable section
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] (G : Graph V)

def nbr (x : V) := univ.filter (G.adj x)
def outside (x : V) := univ \ insert x (nbr G x)
def misses (a b : V) := univ \ (nbr G a ∪ nbr G b)
def common (a b : V) := nbr G a ∩ nbr G b

@[simp] lemma mem_nbr {x y : V} : x ∈ nbr G y ↔ G.adj y x := by simp [nbr]
@[simp] lemma mem_out {x y : V} : x ∈ outside G y ↔ x ≠ y ∧ ¬ G.adj y x := by simp [outside]
@[simp] lemma mem_miss {x a b : V} : x ∈ misses G a b ↔ ¬ G.adj a x ∧ ¬ G.adj b x := by simp [misses]
@[simp] lemma mem_common {x a b : V} : x ∈ common G a b ↔ G.adj a x ∧ G.adj b x := by simp [common]

lemma partition (x : V) : #(outside G x) + (#(nbr G x) + 1) = Fintype.card V := by
  have h := card_sdiff_add_card_eq_card (subset_univ (insert x (nbr G x)))
  rw [card_insert_of_notMem (by simp [G.loop]), card_univ] at h
  exact h

lemma doubleCount (a b : V) :
    #(misses G a b) + (#(nbr G a) + #(nbr G b)) = Fintype.card V + #(common G a b) := by
  unfold common misses
  rw [← card_union_add_card_inter, ← Nat.add_assoc,
    card_sdiff_add_card_eq_card (subset_univ _), card_univ]

/-- The only properties needed from the exceptional graph. -/
structure Hard (O : Finset V) : Prop where
  missesThree : ∀ p, 3 ≤ #(O \ nbr G p)
  dominates : ∀ a ∈ O, ∀ b ∈ O, G.adj a b → ∀ x ∈ O, G.adj a x ∨ G.adj b x
  overlap : ∀ a ∈ O, ∀ b ∈ O, G.adj a b → 2 ≤ #(common G a b)

def Interior (a b c d x : V) := x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d

/-- The local implications to be proved by centre lifting and vertex deletion. -/
structure Local (a b c d : V) : Prop where
  endpt : ∀ p, p = a ∨ p = b → 9 ≤ #(outside G p) ∧
    (#(outside G p) ≤ 9 → Hard G (outside G p))
  inner : ∀ v ∈ misses G a b, Interior a b c d v → Hard G (outside G v)

omit [Fintype V] in
lemma clique_bound (S : Finset V)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.adj x y) : #S ≤ 3 := by
  by_contra! big
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < #S by omega)
  have h1 := card_erase_add_one hw
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp
    (show 2 < #(S.erase w) by omega)
  obtain ⟨xw,xs⟩ := mem_erase.mp hx
  obtain ⟨yw,ys⟩ := mem_erase.mp hy
  obtain ⟨zw,zs⟩ := mem_erase.mp hz
  exact G.free (h w hw x xs xw.symm) (h w hw y ys yw.symm) (h w hw z zs zw.symm)
    (h x xs y ys hxy) (h x xs z zs hxz) (h y ys z zs hyz)

theorem countImpossible (a b c d : V) (hab : G.adj a b) (hcd : G.adj c d)
    (hn : Fintype.card V ≤ 18) (L : Local G a b c d) : False := by
  obtain ⟨ha,ha'⟩ := L.endpt a (.inl rfl)
  obtain ⟨hb,_⟩ := L.endpt b (.inr rfl)
  have ea := partition G a
  have eb := partition G b
  have ec := doubleCount G a b
  have out (v : V) (hv : v ∈ misses G a b) :
      a ∈ outside G v ∧ b ∈ outside G v := by
    obtain ⟨h1,h2⟩ := (mem_miss G).mp hv
    constructor
    · exact (mem_out G).mpr ⟨fun e => h2 (e ▸ G.sym hab), fun h => h1 (G.sym h)⟩
    · exact (mem_out G).mpr ⟨fun e => h1 (e ▸ hab), fun h => h2 (G.sym h)⟩
  have sees (v x : V) (hv : v ∈ misses G a b) (hx : x ∈ misses G a b)
      (ne : v ≠ x) (hi : Interior a b c d v) : G.adj v x := by
    by_contra he
    obtain ⟨av,bv⟩ := out v hv
    obtain ⟨n,m⟩ := (mem_miss G).mp hx
    exact ((L.inner v hv hi).dominates a av b bv hab x
      ((mem_out G).mpr ⟨ne.symm,he⟩)).elim n m
  have ext (v : V) (hv : v ∈ misses G a b) (hi : ¬ Interior a b c d v) : v = c ∨ v = d := by
    obtain ⟨av,bv⟩ := out v hv
    exact or_iff_not_imp_left.mpr fun h => Classical.byContradiction fun k =>
      hi ⟨((mem_out G).mp av).1.symm, ((mem_out G).mp bv).1.symm,h,k⟩
  have bound := clique_bound G (misses G a b) (by
    intro x hx y hy ne
    by_cases ix : Interior a b c d x
    · exact sees x y hx hy ne ix
    by_cases iy : Interior a b c d y
    · exact G.sym (sees y x hy hx ne.symm iy)
    rcases ext x hx ix with rfl|rfl <;> rcases ext y hy iy with h|h <;>
      subst_vars <;> first | exact hcd | exact G.sym hcd | exact False.elim (ne rfl))
  have pair : misses G a b ⊆ ({c,d} : Finset V) := by
    intro x hx
    by_cases ix : Interior a b c d x
    · obtain ⟨av,bv⟩ := out x hx
      have := (L.inner x hx ix).overlap a av b bv hab
      omega
    simpa using ext x hx ix
  have small : #(misses G a b) ≤ 2 :=
    (card_le_card pair).trans (by simpa using card_insert_le c ({d} : Finset V))
  have large := (ha' (by omega)).missesThree b
  have sub : (outside G a \ nbr G b) ⊆ misses G a b := by
    intro x hx
    simp only [mem_sdiff, mem_out, mem_nbr] at hx
    exact (mem_miss G).mpr ⟨hx.1.2,hx.2⟩
  have := card_le_card sub
  omega
end
end TriangleSenders
