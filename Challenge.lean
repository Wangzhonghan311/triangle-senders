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

/-- Every pair of distinct edges admits a separating valid colouring. -/
theorem separate {V : Type} [Fintype V] (G : Graph V) (a b c d : V)
    (hn : Fintype.card V ≤ 18) (ab : G.adj a b) (cd : G.adj c d)
    (different : Distinct a b c d) : Separates G a b c d := by sorry

/-- In particular, a positive sender has order at least nineteen. -/
theorem sender_order {V : Type} [Fintype V] (G : Graph V) (a b c d : V)
    (h : Positive G a b c d) : 19 ≤ Fintype.card V := by sorry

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

/-- The six-copy gluing is four-clique-free and Ramsey for triangles.
The lower bound concerns this construction only. -/
theorem six_copies {V : Type} [Fintype V] (G : Graph V) (a b c d : V)
    (h : Positive G a b c d) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    ∃ (W : Type) (_ : Fintype W) (H : Graph W),
      Glued G a b c d H ∧ (∀ f, ¬Valid H f) ∧
      Fintype.card W = 6 * Fintype.card V - 13 ∧ 101 ≤ Fintype.card W :=
  by sorry
end TriangleSenders
