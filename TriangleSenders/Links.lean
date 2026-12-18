module
public import TriangleSenders.Bits

@[expose] public section
set_option Elab.async false
namespace TriangleSenders.Links
open Bits
abbrev J := Fin 7
def code (x y : J) : Nat := let z := max x.val y.val; z*(z-1)/2 + min x.val y.val
def edge (x y : J) : Mask := if x = y then 0 else column 21 (code x y)
def tri : Mask := anyM 7 fun x => anyM 7 fun y => anyM 7 fun z =>
  if x < y ∧ y < z then edge x y &&& edge x z &&& edge y z else 0

def pass (k : ℕ) (p : Mask × Mask) (x y : J) : Mask × Mask :=
  if x < y ∧ k.testBit x.val = k.testBit y.val then
    (p.1 ||| edge x y, p.2 ||| (p.1 &&& edge x y))
  else p

def tally (k : ℕ) (s : List (J × J)) : Mask × Mask :=
  s.foldr (fun e p => pass k p e.1 e.2) (0,0)
def pairs : List (J × J) := (List.finRange 7).flatMap fun x => (List.finRange 7).map fun y => (x,y)
def good : Mask := choices 64 fun k => full (2^21) ^^^ (tally k pairs).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem check : tri ||| good = full (2^21) := by decide +kernel

def live (i k : ℕ) (e : J × J) : Prop :=
  e.1 < e.2 ∧ k.testBit e.1.val = k.testBit e.2.val ∧ Has i (edge e.1 e.2)

theorem once (i k : ℕ) (s : List (J × J)) :
    (∀ e ∈ s, live i k e → Has i (tally k s).1) ∧
    (¬ Has i (tally k s).2 → ∀ e ∈ s, live i k e → ∀ f ∈ s, live i k f → e = f) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have h : tally k (a::s) = pass k (tally k s) a.1 a.2 := rfl
    rw [h]
    unfold pass
    split
    next h =>
      simp only [has_or,has_and,List.mem_cons]
      constructor
      · intro e he u
        rcases he with rfl|he
        · exact .inr u.2.2
        exact .inl (ih.1 e he u)
      intro bad e he u f hf v
      rcases he with rfl|he <;> rcases hf with rfl|hf
      · rfl
      · exact (bad (.inr ⟨ih.1 f hf v,u.2.2⟩)).elim
      · exact (bad (.inr ⟨ih.1 e he u,v.2.2⟩)).elim
      exact ih.2 (fun t => bad (.inl t)) e he u f hf v
    next h =>
      have inc (e : J × J) (he : e ∈ a::s) (u : live i k e) : e ∈ s :=
        (List.mem_cons.mp he).resolve_left fun eq => h (eq ▸ ⟨u.1,u.2.1⟩)
      exact ⟨fun e he u => ih.1 e (inc e he u) u,
        fun t e he u f hf v => ih.2 t e (inc e he u) u f (inc f hf v) v⟩

set_option maxHeartbeats 0 in
theorem keys : (∀ x y : J, x ≠ y → code x y < 21) ∧
    ∀ x y z w : J, x ≠ y → z ≠ w → code x y = code z w →
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by decide +kernel

theorem cut (A : Reln J) (s : ∀ ⦃x y⦄, A x y → A y x) (l : ∀ x, ¬ A x x)
    (t : ∀ ⦃x y z⦄, A x y → A x z → A y z → False) :
    ∃ m : J → Prop, ∀ x y, A x y → (m x ↔ m y) → ∀ z w, A z w → (m z ↔ m w) →
      (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  let f (b : Nat) := ∃ x y, A x y ∧ code x y = b
  let i := encode 21 f
  obtain ⟨lt,dig⟩ := encode_spec 21 f
  have ne {x y} (h : A x y) : x ≠ y := by rintro rfl; exact l x h
  have adj (x y) : Has i (edge x y) ↔ A x y := by
    rw [edge]
    split
    next h => subst y; simp [l]
    next n =>
      have b := keys.1 x y n
      rw [has_column _ _ _ b, and_iff_right lt,dig _ b]
      constructor
      · rintro ⟨z,w,a,e⟩
        rcases keys.2 z w x y (ne a) n e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact a
        exact s a
      exact fun a => ⟨_,_,a,rfl⟩
  have h : Has i (tri ||| good) := check ▸ (has_full _ _).mpr lt
  rw [has_or] at h
  rcases h with h|h
  · simp only [tri,has_any] at h
    obtain ⟨x,y,z,h⟩ := h
    split at h
    · simp only [has_and,adj] at h
      exact (t h.1.1 h.1.2 h.2).elim
    exact (has_zero i h).elim
  rw [good,has_choices] at h
  obtain ⟨k,_,hk⟩ := h
  have only := (once i k pairs).2 ((has_neg ((has_full _ _).mpr lt) _).mp hk)
  let m (x : J) := k.testBit x.val = true
  have ord (x y : J) (a : A x y) (e : m x ↔ m y) :
      live i k (x,y) ∨ live i k (y,x) := by
    have eq : k.testBit x.val = k.testBit y.val := Bool.eq_iff_iff.mpr e
    rcases lt_or_gt_of_ne (ne a) with b|b
    · exact .inl ⟨b,eq,(adj _ _).mpr a⟩
    exact .inr ⟨b,eq.symm,(adj _ _).mpr (s a)⟩
  have mem (x y : J) : (x,y) ∈ pairs := by simp [pairs]
  refine ⟨m,?_⟩
  intro x y a e z w b g
  rcases ord x y a e with p|p <;> rcases ord z w b g with q|q <;>
    have eq := only _ (mem _ _) p _ (mem _ _) q <;> simp only [Prod.mk.injEq] at eq
  · exact .inl eq
  · exact .inr eq
  · exact .inr eq.symm
  exact .inl eq.symm

end TriangleSenders.Links
