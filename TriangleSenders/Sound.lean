module
public import TriangleSenders.Schemes
@[expose] public section
noncomputable section
namespace TriangleSenders.Rows
open Bits Grid Finset
open scoped Classical

variable {i k : ℕ}
theorem pivot_unique (u : Has i U) {x y z : J} (a : Has i (pivot k x y)) (b : Has i (pivot k x z)) : y = z := by
  have dig (w : J) (e : Has i (pivot k x w)) (j : Fin 4) :
      Has i (digits k x.val j.val) ↔ (w.val+1).testBit j.val = true := by
    have h := (has_all u _ _).mp ((has_and _ _ _).mp e).2 j
    cases p : (w.val+1).testBit j.val <;> simp [p,has_neg u] at h ⊢ <;> assumption
  have sep : ∀ y z : J, (∀ j : Fin 4, ((y.val+1).testBit j.val = true ↔
      (z.val+1).testBit j.val = true)) → y = z := by decide +kernel
  exact sep y z fun j => (dig _ a j).symm.trans (dig _ b j)

theorem red_sym (k : ℕ) (x y : J) : red k x y = red k y x := by
  simp only [red,Nat.or_comm (pivot k x y) (pivot k y x)]

theorem sortedBad (R : Reln J) (sym : ∀ ⦃x y⦄, R x y → R y x) (irrefl : ∀ x, ¬R x x)
    (bad : ∀ x y z, x < y → y < z → R x y → R x z → R y z → False)
    (x y z : J) (xy : R x y) (xz : R x z) (yz : R y z) : False := by
  have cmp {p q : J} (a : R p q) : p < q ∨ q < p :=
    lt_or_gt_of_ne (by rintro rfl; exact irrefl p a)
  rcases cmp xy with a|a
  · rcases cmp yz with b|b
    · exact bad x y z a b xy xz yz
    rcases cmp xz with c|c
    · exact bad x z y c b xz xy (sym yz)
    exact bad z x y c a (sym xz) (sym yz) xy
  rcases cmp xz with c|c
  · exact bad y x z a c (sym xy) yz xz
  rcases cmp yz with b|b
  · exact bad y z x b c yz (sym xy) (sym xz)
  exact bad z y x b a (sym yz) (sym xz) (sym xy)

theorem noPair (u : Has i U) (h : U &&& invalid k = 0)
    (x y : J) (xy : x < y) (e : Has i (base x y)) :
    ¬ Has i ((blue k x y &&& danger k x y &&& danger k y x) |||
      anyM 9 (fun z => if y < z then
        base x z &&& base y z &&& ((red k x y &&& red k x z &&& red k y z) |||
        (blue k x y &&& blue k x z &&& blue k y z)) else 0)) := by
  intro bad
  apply has_zero i
  rw [←h,has_and,invalid,has_any]
  refine ⟨u,x,?_⟩
  rw [has_any]
  exact ⟨y,by rw [ite_eq_left xy,has_and]; exact ⟨e,bad⟩⟩

theorem noMono (u : Has i U) (h : U &&& invalid k = 0)
    (l : ∀ x, ¬ Has i (base x x)) (x y z : J)
    (a : Has i (base x y)) (b : Has i (base x z)) (c : Has i (base y z))
    (p : Has i (blue k x y) ↔ Has i (blue k x z))
    (q : Has i (blue k x y) ↔ Has i (blue k y z)) : False := by
  let R (w t : J) := Has i (base w t) ∧ (Has i (blue k x y) ↔ Has i (blue k w t))
  have s : ∀ ⦃w t⦄, R w t → R t w := by
    intro w t d
    unfold R at *
    rw [edge_sym t w]
    unfold blue
    rw [red_sym k t w]; exact d
  refine sortedBad R s (fun w d => l w d.1) ?_ x y z ⟨a,.rfl⟩ ⟨b,p⟩ ⟨c,q⟩
  rintro w t v wt tv ⟨d,f⟩ ⟨e,g⟩ ⟨j,r⟩
  apply noPair u h w t wt d
  rw [has_or]
  right
  rw [has_any]
  refine ⟨v,?_⟩
  rw [ite_eq_left tv]
  simp only [has_and,has_or]
  refine ⟨⟨e,j⟩,?_⟩
  by_cases xy : Has i (blue k x y)
  · exact .inr ⟨⟨f.mp xy,g.mp xy⟩,r.mp xy⟩
  simp only [blue,has_neg u] at f g r xy
  exact .inl ⟨⟨Classical.byContradiction (fun n => xy (f.mpr n)),
    Classical.byContradiction (fun n => xy (g.mpr n))⟩,
    Classical.byContradiction (fun n => xy (r.mpr n))⟩

theorem compatible (u : Has i U) (h : U &&& invalid k = 0) (x z : J) (n : x ≠ z)
    (a : Has i (base x z)) (b : Has i (blue k x z)) (y w : J)
    (f : Has i (pivot k x y)) (g : Has i (pivot k z w)) :
    Has i (base y z) ∨ Has i (base x w) := by
  by_contra! no
  have d : Has i (danger k x z) := by
    rw [danger,has_any]
    exact ⟨y,(has_and _ _ _).mpr ⟨f,(has_neg u _).mpr no.1⟩⟩
  have e : Has i (danger k z x) := by
    rw [danger,has_any]
    exact ⟨w,(has_and _ _ _).mpr ⟨g,(has_neg u _).mpr (by rw [edge_sym]; exact no.2)⟩⟩
  rcases lt_or_gt_of_ne n with t|t
  · apply noPair u h _ _ t a
    rw [has_or]; exact .inl ((has_and _ _ _).mpr ⟨(has_and _ _ _).mpr ⟨b,d⟩,e⟩)
  rw [edge_sym] at a
  rw [blue,red_sym] at b
  apply noPair u h _ _ t a
  rw [has_or]; exact .inl ((has_and _ _ _).mpr ⟨(has_and _ _ _).mpr ⟨b,e⟩,d⟩)

end TriangleSenders.Rows
