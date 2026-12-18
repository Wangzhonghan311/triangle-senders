module
public import TriangleSenders.Cover
public import TriangleSenders.Pad
public import TriangleSenders.Pivots
@[expose] public section
noncomputable section
set_option Elab.async false
namespace TriangleSenders.Rows
open Grid Bits Data
set_option maxRecDepth 4096
set_option maxHeartbeats 0
def digits : Nat → Nat → Nat → Nat
  | 0 => p0
  | 1 => p1
  | 2 => p2
  | 3 => p3
  | 4 => p4
  | 5 => p5
  | 6 => p6
  | 7 => p7
  | 8 => p8
  | 9 => p9
  | 10 => p10
  | 11 => p11
  | 12 => p12
  | 13 => p13
  | 14 => p14
  | 15 => p15
  | 16 => p16
  | 17 => p17
  | 18 => p18
  | 19 => p19
  | 20 => p20
  | 21 => p21
  | 22 => p22
  | 23 => p23
  | 24 => p24
  | 25 => p25
  | 26 => p26
  | 27 => p27
  | 28 => p28
  | 29 => p29
  | 30 => p30
  | 31 => p31
  | 32 => p32
  | 33 => p33
  | 34 => p34
  | 35 => p35
  | 36 => p36
  | 37 => p37
  | 38 => p38
  | 39 => p39
  | 40 => p40
  | 41 => p41
  | 42 => p42
  | 43 => p43
  | 44 => p44
  | 45 => p45
  | 46 => p46
  | 47 => p47
  | 48 => p48
  | 49 => p49
  | 50 => p50
  | _ => p0
def U := (full 103164) ^^^ (2^16199)
def ptr (k : ℕ) (x y : J) : Mask := allM U 4 fun b =>
  if (y.val + 1).testBit b.val then digits k x.val b.val else U ^^^ digits k x.val b.val
def pivot (k : ℕ) (x y : J) := base x y &&& ptr k x y
def red (k : ℕ) (x y : J) := pivot k x y ||| pivot k y x
def blue (k : ℕ) (x y : J) := U ^^^ red k x y
def bare (k : ℕ) (x : J) := U ^^^ anyM 9 (pivot k x)
def danger (k : ℕ) (x z : J) := anyM 9 fun y => pivot k x y &&& (U ^^^ base y z)

def invalid (k : ℕ) : Mask :=
  anyM 9 fun x => anyM 9 fun y => if x < y then
    base x y &&& ((blue k x y &&& danger k x y &&& danger k y x) |||
    anyM 9 (fun z => if y < z then
      base x z &&& base y z &&& ((red k x y &&& red k x z &&& red k y z) |||
      (blue k x y &&& blue k x z &&& blue k y z)) else 0))
    else 0

def across (x y z : J) :=
  (choices 51 fun k => blue k x y &&& bare k z) |||
  (anyM 9 fun w => (choices 51 fun k => blue k x y &&& pivot k z w) &&&
    (choices 51 fun k => red k x y &&& pivot k z w))

def collision (x y : J) := anyM 9 fun z => anyM 9 fun w =>
  if z < w ∧ (x ≠ z ∨ y ≠ w) then
    base z w &&& (U ^^^ choices 51 (fun k => red k x y ^^^ red k z w)) else 0

def failure (x y : J) := U &&& base x y &&&
  ((U ^^^ choices 51 (fun k => red k x y)) ||| collision x y |||
    anyM 9 (fun z => U ^^^ across x y z))

end TriangleSenders.Rows
