module
public import TriangleSenders.Gluing
public section
namespace TriangleSenders
theorem separate {V : Type} [Fintype V] (G : Graph V) (a b c d : V)
    (hn : Fintype.card V ≤ 18) (ab : G.adj a b) (cd : G.adj c d)
    (different : Distinct a b c d) : Separates G a b c d :=
  (complete G a b c d).1 hn ab cd different
theorem sender_order {V : Type} [Fintype V] (G : Graph V) (a b c d : V)
    (h : Positive G a b c d) : 19 ≤ Fintype.card V :=
  (complete G a b c d).2 h
/-- The six-copy gluing is four-clique-free and Ramsey for triangles.
The lower bound concerns this construction only. -/
theorem six_copies {V : Type} [Fintype V] (G : Graph V) (a b c d : V)
    (h : Positive G a b c d) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    ∃ (W : Type) (_ : Fintype W) (H : Graph W),
      Glued G a b c d H ∧ (∀ f, ¬Valid H f) ∧
      Fintype.card W = 6 * Fintype.card V - 13 ∧ 101 ≤ Fintype.card W :=
  by
    have e : Six.Ends a b c d := ⟨G.ne h.1,ac,ad,bc,bd,G.ne h.2.1⟩
    refine ⟨Six.Space a b c d,inferInstance,Six.unionGraph a b c d G e h.1 h.2.1,
      Six.gluing a b c d G e h.1 h.2.1,Six.arrows a b c d G e h,?_⟩
    have bound := (complete G a b c d).2 h
    rw [Six.size a b c d e]
    omega
end TriangleSenders
