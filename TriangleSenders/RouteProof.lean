module
public import TriangleSenders.Routes
public import TriangleSenders.Routed

@[expose] public section
noncomputable section
set_option Elab.async false
namespace TriangleSenders.Grid
open Bits Data
abbrev J := Fin 9
abbrev Table := J → J → Mask
def base (x y : J) : Mask := row (min x.val y.val) (max x.val y.val)
def routed (x y : J) : Mask := target (min x.val y.val) (max x.val y.val)
def sel (m a b : Mask) : Mask := b ^^^ (m &&& (a ^^^ b))
def step (t : ℕ × Bool × Mask) (v : Mask) : Mask :=
  sel (t.2.2 <<< t.1) (v <<< t.1) (if t.2.1 then v else sel t.2.2 (v >>> t.1) v)
def route (l : List (ℕ × Bool × Mask)) (v : Mask) : Mask :=
  l.foldl (fun a t => step t a) v

theorem has_sel (i m a b : ℕ) : Has i (sel m a b) ↔ if Has i m then Has i a else Has i b := by
  simp only [sel,Has,Nat.testBit_xor,Nat.testBit_and]
  cases m.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> decide

theorem source (l : List (ℕ × Bool × Mask)) (i : ℕ) :
    ∃ j, ∀ a, Has i (route l a) ↔ Has j a := by
  induction l generalizing i with
  | nil => exact ⟨i,fun _ => .rfl⟩
  | cons t l ih =>
    obtain ⟨j,h⟩ := ih i
    have e (a : ℕ) : Has i (route (t::l) a) ↔ Has j (step t a) := h _
    by_cases p : Has j (t.2.2 <<< t.1)
    · have le : t.1 ≤ j := by
        have e1 := p
        simp only [Has,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at e1
        exact e1.1
      refine ⟨j-t.1,fun a => ?_⟩
      rw [e,step,has_sel,ite_eq_left p]
      simp [Has,Nat.testBit_shiftLeft,le]
    by_cases b : t.2.1 = true
    · exact ⟨j, fun a => by rw [e,step,has_sel,ite_eq_right p,ite_eq_left b]⟩
    by_cases m : Has j t.2.2
    · exact ⟨t.1+j,fun a => by
        rw [e,step,has_sel,ite_eq_right p,ite_eq_right b,has_sel,ite_eq_left m]
        simp [Has,Nat.testBit_shiftRight]⟩
    exact ⟨j,fun a => by rw [e,step,has_sel,ite_eq_right p,ite_eq_right b,has_sel,ite_eq_right m]⟩

set_option maxHeartbeats 0
set_option maxRecDepth 4096
theorem r0 : ∀ y : J, route routes (base 0 y) = routed 0 y := by decide +kernel
theorem r1 : ∀ y : J, route routes (base 1 y) = routed 1 y := by decide +kernel
theorem r2 : ∀ y : J, route routes (base 2 y) = routed 2 y := by decide +kernel
theorem r3 : ∀ y : J, route routes (base 3 y) = routed 3 y := by decide +kernel
theorem r4 : ∀ y : J, route routes (base 4 y) = routed 4 y := by decide +kernel
theorem r5 : ∀ y : J, route routes (base 5 y) = routed 5 y := by decide +kernel
theorem r6 : ∀ y : J, route routes (base 6 y) = routed 6 y := by decide +kernel
theorem r7 : ∀ y : J, route routes (base 7 y) = routed 7 y := by decide +kernel
theorem r8 : ∀ y : J, route routes (base 8 y) = routed 8 y := by decide +kernel
theorem all_valid : route routes (full 103164) = full (2^21) := by decide +kernel

theorem checked (x y : J) : route routes (base x y) = routed x y := by
  have p : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by revert x; decide
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact r0 y
  exact r1 y
  exact r2 y
  exact r3 y
  exact r4 y
  exact r5 y
  exact r6 y
  exact r7 y
  exact r8 y

theorem target_is_row (i : ℕ) (hi : i < 2^21) :
    ∃ j < 103164, ∀ x y, Has i (routed x y) ↔ Has j (base x y) := by
  obtain ⟨j,h⟩ := source routes i
  refine ⟨j, (has_full _ _).mp ((h _).mp ?_), fun x y => ?_⟩
  · rw [all_valid]; exact (has_full _ _).mpr hi
  rw [← checked]; exact h _
end TriangleSenders.Grid
