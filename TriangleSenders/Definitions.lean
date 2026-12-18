module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

/-! # Two prescribed edge colours in a four-clique-free graph
Graphs are given by adjacency on a finite vertex type. A true proposition denotes
blue, a false one red. Colours off the edge set are immaterial.
-/
@[expose] public section
namespace TriangleSenders
variable {V : Type*}

/-- Simple undirected graph without a four-clique. The third field forbids
the six edges among any four vertices. -/
structure Graph (V : Type*) where
  adj : V → V → Prop
  sym : ∀ ⦃x y⦄, adj x y → adj y x
  loop : ∀ x, ¬adj x x
  free : ∀ ⦃w x y z⦄, adj w x → adj w y → adj w z → adj x y → adj x z → adj y z → False

/-- The unordered pairs ab and cd differ. Shared endpoints are allowed. -/
def Distinct (a b c d : V) : Prop := ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))

/-- A symmetric two-colouring in which every triangle has both colours. -/
def Valid (G : Graph V) (f : V → V → Prop) : Prop :=
  (∀ x y, f x y ↔ f y x) ∧
  ∀ x y z, G.adj x y → G.adj x z → G.adj y z →
    (f x y ↔ f x z) → (f x y ↔ f y z) → False

/-- The terminals can be given different colours. -/
def Separates (G : Graph V) (a b c d : V) : Prop :=
  ∃ f, Valid G f ∧ ¬ (f a b ↔ f c d)

/-- There is a valid colouring, but every such colouring identifies these
two distinct terminal edges. -/
def Positive (G : Graph V) (a b c d : V) : Prop :=
  G.adj a b ∧ G.adj c d ∧ Distinct a b c d ∧
  (∃ f, Valid G f) ∧ ¬ Separates G a b c d

/-- The two claims, including the case of incident terminal edges. -/
def Target : Prop :=
  ∀ {W : Type} [Fintype W] (G : Graph W) (a b c d : W),
    (Fintype.card W ≤ 18 → G.adj a b → G.adj c d → Distinct a b c d →
       Separates G a b c d) ∧
    (Positive G a b c d → 19 ≤ Fintype.card W)
end TriangleSenders
