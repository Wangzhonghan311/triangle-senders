module
public import TriangleSenders.RouteProof
@[expose] public section
noncomputable section
set_option Elab.async false
namespace TriangleSenders.Grid
open Bits Data
def univMask := full (2^21)
def period : ℕ → Mask → Mask
  | 0, a => a &&& full 8192
  | n+1, a => period n a ||| (period n a <<< (8192 * 2^n))
def ext (x y : J) : Mask :=
  if x = y then 0 else
  if x = 8 then column 21 (13+y.val) else
  if y = 8 then column 21 (13+x.val) else period 8 (base x y)

def forbidden : Mask := anyM 9 fun x => anyM 9 fun y => anyM 9 fun z =>
  if x < y ∧ y < z ∧ z < 8 then
    ext 8 x &&& ext 8 y &&& ext 8 z &&& ext x y &&& ext x z &&& ext y z
  else 0
def valid := period 8 (full 6431) &&& (univMask ^^^ forbidden)

def rot (x y : J) : Mask := allM univMask 4 fun j =>
  if y.val.testBit j.val then relabel x.val j.val else univMask ^^^ relabel x.val j.val
def diff (x y : J) : Mask := anyM 4 fun j =>
  relabel x.val j.val ^^^ relabel y.val j.val
def mapped (x y : J) : Mask := anyM 9 fun z =>
  rot x z &&& (anyM 9 fun w => rot y w &&& routed z w)

def consistent (x : J) : Mask := anyM 9 fun y => ext x y ^^^ mapped x y

set_option maxHeartbeats 0
set_option maxRecDepth 4096
theorem found : valid &&& (allM univMask 9 (fun x => anyM 9 (rot x))) = valid := by decide +kernel
theorem distinct : valid &&& (allM univMask 9 (fun x =>
    allM univMask 9 fun y => if x = y then univMask else diff x y)) = valid := by decide +kernel
theorem c0 : valid &&& consistent 0 = 0 := by decide +kernel
theorem c1 : valid &&& consistent 1 = 0 := by decide +kernel
theorem c2 : valid &&& consistent 2 = 0 := by decide +kernel
theorem c3 : valid &&& consistent 3 = 0 := by decide +kernel
theorem c4 : valid &&& consistent 4 = 0 := by decide +kernel
theorem c5 : valid &&& consistent 5 = 0 := by decide +kernel
theorem c6 : valid &&& consistent 6 = 0 := by decide +kernel
theorem c7 : valid &&& consistent 7 = 0 := by decide +kernel
theorem c8 : valid &&& consistent 8 = 0 := by decide +kernel
theorem cases9 {P : J → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4)
    (f : P 5) (g : P 6) (h : P 7) (i : P 8) (x : J) : P x := by
  have p : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by revert x; decide
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem checked_map : ∀ x, valid &&& consistent x = 0 :=
  cases9 c0 c1 c2 c3 c4 c5 c6 c7 c8

end TriangleSenders.Grid
