module
public meta import Lean.Elab.Term
/-! Efficient hexadecimal syntax only. The kernel receives a tree of ordinary
natural-number shifts, additions, and literals and the proof does not rely on the correctness of the parser. -/
open Lean Elab Term
public meta section
namespace TriangleSenders
partial def decodeHex (data : ByteArray) (start len : Nat) : Nat := Id.run do
  if len > 12 then
    let m := len / 2
    let high := decodeHex data start m
    let low := decodeHex data (start+m) (len-m)
    return (high <<< (4*(len-m))) ||| low
  let mut acc := 0
  for j in [start:start+len] do
    let ch := data[j]!.toNat
    acc := 16*acc + (if ch < 58 then ch-48 else ch-87)
  return acc
/-- Fixed upper bound on literal width keeps decimal export economical.
Splitting a numeral into chunks does not alter the mask semantics. -/
partial def chunks (data : ByteArray) (start len : Nat) : Expr :=
  if len ≤ 1024 then mkRawNatLit (decodeHex data start len)
  else
    let m := len / 2
    let high := chunks data start m
    let low := chunks data (start+m) (len-m)
    mkApp2 (mkConst ``Nat.add)
      (mkApp2 (mkConst ``Nat.shiftLeft) high (mkRawNatLit (4*(len-m)))) low

elab "mask%" s:str : term => do
  let bytes := s.getString.toUTF8
  return chunks bytes 0 bytes.size
end TriangleSenders
