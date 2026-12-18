module
public import TriangleSenders.Schemes
@[expose] public section
noncomputable section
set_option Elab.async false
namespace TriangleSenders.Rows
open Grid
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem safe0 : U &&& invalid 0 = 0 := by decide +kernel
theorem safe1 : U &&& invalid 1 = 0 := by decide +kernel
theorem safe2 : U &&& invalid 2 = 0 := by decide +kernel
theorem safe3 : U &&& invalid 3 = 0 := by decide +kernel
theorem safe4 : U &&& invalid 4 = 0 := by decide +kernel
theorem safe5 : U &&& invalid 5 = 0 := by decide +kernel
theorem safe6 : U &&& invalid 6 = 0 := by decide +kernel
theorem safe7 : U &&& invalid 7 = 0 := by decide +kernel
theorem safe8 : U &&& invalid 8 = 0 := by decide +kernel
theorem safe9 : U &&& invalid 9 = 0 := by decide +kernel
theorem safe10 : U &&& invalid 10 = 0 := by decide +kernel
theorem safe11 : U &&& invalid 11 = 0 := by decide +kernel
theorem safe12 : U &&& invalid 12 = 0 := by decide +kernel
theorem safe13 : U &&& invalid 13 = 0 := by decide +kernel
theorem safe14 : U &&& invalid 14 = 0 := by decide +kernel
theorem safe15 : U &&& invalid 15 = 0 := by decide +kernel
theorem safe16 : U &&& invalid 16 = 0 := by decide +kernel
theorem safe17 : U &&& invalid 17 = 0 := by decide +kernel
theorem safe18 : U &&& invalid 18 = 0 := by decide +kernel
theorem safe19 : U &&& invalid 19 = 0 := by decide +kernel
theorem safe20 : U &&& invalid 20 = 0 := by decide +kernel
theorem safe21 : U &&& invalid 21 = 0 := by decide +kernel
theorem safe22 : U &&& invalid 22 = 0 := by decide +kernel
theorem safe23 : U &&& invalid 23 = 0 := by decide +kernel
theorem safe24 : U &&& invalid 24 = 0 := by decide +kernel
theorem safe25 : U &&& invalid 25 = 0 := by decide +kernel
theorem safe26 : U &&& invalid 26 = 0 := by decide +kernel
theorem safe27 : U &&& invalid 27 = 0 := by decide +kernel
theorem safe28 : U &&& invalid 28 = 0 := by decide +kernel
theorem safe29 : U &&& invalid 29 = 0 := by decide +kernel
theorem safe30 : U &&& invalid 30 = 0 := by decide +kernel
theorem safe31 : U &&& invalid 31 = 0 := by decide +kernel
theorem safe32 : U &&& invalid 32 = 0 := by decide +kernel
theorem safe33 : U &&& invalid 33 = 0 := by decide +kernel
theorem safe34 : U &&& invalid 34 = 0 := by decide +kernel
theorem safe35 : U &&& invalid 35 = 0 := by decide +kernel
theorem safe36 : U &&& invalid 36 = 0 := by decide +kernel
theorem safe37 : U &&& invalid 37 = 0 := by decide +kernel
theorem safe38 : U &&& invalid 38 = 0 := by decide +kernel
theorem safe39 : U &&& invalid 39 = 0 := by decide +kernel
theorem safe40 : U &&& invalid 40 = 0 := by decide +kernel
theorem safe41 : U &&& invalid 41 = 0 := by decide +kernel
theorem safe42 : U &&& invalid 42 = 0 := by decide +kernel
theorem safe43 : U &&& invalid 43 = 0 := by decide +kernel
theorem safe44 : U &&& invalid 44 = 0 := by decide +kernel
theorem safe45 : U &&& invalid 45 = 0 := by decide +kernel
theorem safe46 : U &&& invalid 46 = 0 := by decide +kernel
theorem safe47 : U &&& invalid 47 = 0 := by decide +kernel
theorem safe48 : U &&& invalid 48 = 0 := by decide +kernel
theorem safe49 : U &&& invalid 49 = 0 := by decide +kernel
theorem safe50 : U &&& invalid 50 = 0 := by decide +kernel
theorem allSafe (k : ℕ) (h : k < 51) : U &&& invalid k = 0 := by
  match k with
  | 0 => exact safe0
  | 1 => exact safe1
  | 2 => exact safe2
  | 3 => exact safe3
  | 4 => exact safe4
  | 5 => exact safe5
  | 6 => exact safe6
  | 7 => exact safe7
  | 8 => exact safe8
  | 9 => exact safe9
  | 10 => exact safe10
  | 11 => exact safe11
  | 12 => exact safe12
  | 13 => exact safe13
  | 14 => exact safe14
  | 15 => exact safe15
  | 16 => exact safe16
  | 17 => exact safe17
  | 18 => exact safe18
  | 19 => exact safe19
  | 20 => exact safe20
  | 21 => exact safe21
  | 22 => exact safe22
  | 23 => exact safe23
  | 24 => exact safe24
  | 25 => exact safe25
  | 26 => exact safe26
  | 27 => exact safe27
  | 28 => exact safe28
  | 29 => exact safe29
  | 30 => exact safe30
  | 31 => exact safe31
  | 32 => exact safe32
  | 33 => exact safe33
  | 34 => exact safe34
  | 35 => exact safe35
  | 36 => exact safe36
  | 37 => exact safe37
  | 38 => exact safe38
  | 39 => exact safe39
  | 40 => exact safe40
  | 41 => exact safe41
  | 42 => exact safe42
  | 43 => exact safe43
  | 44 => exact safe44
  | 45 => exact safe45
  | 46 => exact safe46
  | 47 => exact safe47
  | 48 => exact safe48
  | 49 => exact safe49
  | 50 => exact safe50
  | _+51 => omega
theorem d01 : failure 0 1 = 0 := by decide +kernel
theorem d02 : failure 0 2 = 0 := by decide +kernel
theorem d03 : failure 0 3 = 0 := by decide +kernel
theorem d04 : failure 0 4 = 0 := by decide +kernel
theorem d05 : failure 0 5 = 0 := by decide +kernel
theorem d06 : failure 0 6 = 0 := by decide +kernel
theorem d07 : failure 0 7 = 0 := by decide +kernel
theorem d08 : failure 0 8 = 0 := by decide +kernel
theorem test0 : ∀ y : J, 0 < y → failure 0 y = 0 := by
  apply cases9
  · exact fun h => False.elim ((by decide : ¬ (0 : J) < 0) h)
  · exact fun _ => d01
  · exact fun _ => d02
  · exact fun _ => d03
  · exact fun _ => d04
  · exact fun _ => d05
  · exact fun _ => d06
  · exact fun _ => d07
  · exact fun _ => d08
theorem d12 : failure 1 2 = 0 := by decide +kernel
theorem d13 : failure 1 3 = 0 := by decide +kernel
theorem d14 : failure 1 4 = 0 := by decide +kernel
theorem d15 : failure 1 5 = 0 := by decide +kernel
theorem d16 : failure 1 6 = 0 := by decide +kernel
theorem d17 : failure 1 7 = 0 := by decide +kernel
theorem d18 : failure 1 8 = 0 := by decide +kernel
theorem test1 : ∀ y : J, 1 < y → failure 1 y = 0 := by
  apply cases9
  · exact fun h => False.elim ((by decide : ¬ (1 : J) < 0) h)
  · exact fun h => False.elim ((by decide : ¬ (1 : J) < 1) h)
  · exact fun _ => d12
  · exact fun _ => d13
  · exact fun _ => d14
  · exact fun _ => d15
  · exact fun _ => d16
  · exact fun _ => d17
  · exact fun _ => d18
theorem d23 : failure 2 3 = 0 := by decide +kernel
theorem d24 : failure 2 4 = 0 := by decide +kernel
theorem d25 : failure 2 5 = 0 := by decide +kernel
theorem d26 : failure 2 6 = 0 := by decide +kernel
theorem d27 : failure 2 7 = 0 := by decide +kernel
theorem d28 : failure 2 8 = 0 := by decide +kernel
theorem test2 : ∀ y : J, 2 < y → failure 2 y = 0 := by
  apply cases9
  · exact fun h => False.elim ((by decide : ¬ (2 : J) < 0) h)
  · exact fun h => False.elim ((by decide : ¬ (2 : J) < 1) h)
  · exact fun h => False.elim ((by decide : ¬ (2 : J) < 2) h)
  · exact fun _ => d23
  · exact fun _ => d24
  · exact fun _ => d25
  · exact fun _ => d26
  · exact fun _ => d27
  · exact fun _ => d28
theorem d34 : failure 3 4 = 0 := by decide +kernel
theorem d35 : failure 3 5 = 0 := by decide +kernel
theorem d36 : failure 3 6 = 0 := by decide +kernel
theorem d37 : failure 3 7 = 0 := by decide +kernel
theorem d38 : failure 3 8 = 0 := by decide +kernel
theorem test3 : ∀ y : J, 3 < y → failure 3 y = 0 := by
  apply cases9
  · exact fun h => False.elim ((by decide : ¬ (3 : J) < 0) h)
  · exact fun h => False.elim ((by decide : ¬ (3 : J) < 1) h)
  · exact fun h => False.elim ((by decide : ¬ (3 : J) < 2) h)
  · exact fun h => False.elim ((by decide : ¬ (3 : J) < 3) h)
  · exact fun _ => d34
  · exact fun _ => d35
  · exact fun _ => d36
  · exact fun _ => d37
  · exact fun _ => d38
theorem d45 : failure 4 5 = 0 := by decide +kernel
theorem d46 : failure 4 6 = 0 := by decide +kernel
theorem d47 : failure 4 7 = 0 := by decide +kernel
theorem d48 : failure 4 8 = 0 := by decide +kernel
theorem test4 : ∀ y : J, 4 < y → failure 4 y = 0 := by
  apply cases9
  · exact fun h => False.elim ((by decide : ¬ (4 : J) < 0) h)
  · exact fun h => False.elim ((by decide : ¬ (4 : J) < 1) h)
  · exact fun h => False.elim ((by decide : ¬ (4 : J) < 2) h)
  · exact fun h => False.elim ((by decide : ¬ (4 : J) < 3) h)
  · exact fun h => False.elim ((by decide : ¬ (4 : J) < 4) h)
  · exact fun _ => d45
  · exact fun _ => d46
  · exact fun _ => d47
  · exact fun _ => d48
theorem d56 : failure 5 6 = 0 := by decide +kernel
theorem d57 : failure 5 7 = 0 := by decide +kernel
theorem d58 : failure 5 8 = 0 := by decide +kernel
theorem test5 : ∀ y : J, 5 < y → failure 5 y = 0 := by
  apply cases9
  · exact fun h => False.elim ((by decide : ¬ (5 : J) < 0) h)
  · exact fun h => False.elim ((by decide : ¬ (5 : J) < 1) h)
  · exact fun h => False.elim ((by decide : ¬ (5 : J) < 2) h)
  · exact fun h => False.elim ((by decide : ¬ (5 : J) < 3) h)
  · exact fun h => False.elim ((by decide : ¬ (5 : J) < 4) h)
  · exact fun h => False.elim ((by decide : ¬ (5 : J) < 5) h)
  · exact fun _ => d56
  · exact fun _ => d57
  · exact fun _ => d58
theorem d67 : failure 6 7 = 0 := by decide +kernel
theorem d68 : failure 6 8 = 0 := by decide +kernel
theorem test6 : ∀ y : J, 6 < y → failure 6 y = 0 := by
  apply cases9
  · exact fun h => False.elim ((by decide : ¬ (6 : J) < 0) h)
  · exact fun h => False.elim ((by decide : ¬ (6 : J) < 1) h)
  · exact fun h => False.elim ((by decide : ¬ (6 : J) < 2) h)
  · exact fun h => False.elim ((by decide : ¬ (6 : J) < 3) h)
  · exact fun h => False.elim ((by decide : ¬ (6 : J) < 4) h)
  · exact fun h => False.elim ((by decide : ¬ (6 : J) < 5) h)
  · exact fun h => False.elim ((by decide : ¬ (6 : J) < 6) h)
  · exact fun _ => d67
  · exact fun _ => d68
theorem d78 : failure 7 8 = 0 := by decide +kernel
theorem test7 : ∀ y : J, 7 < y → failure 7 y = 0 := by
  apply cases9
  · exact fun h => False.elim ((by decide : ¬ (7 : J) < 0) h)
  · exact fun h => False.elim ((by decide : ¬ (7 : J) < 1) h)
  · exact fun h => False.elim ((by decide : ¬ (7 : J) < 2) h)
  · exact fun h => False.elim ((by decide : ¬ (7 : J) < 3) h)
  · exact fun h => False.elim ((by decide : ¬ (7 : J) < 4) h)
  · exact fun h => False.elim ((by decide : ¬ (7 : J) < 5) h)
  · exact fun h => False.elim ((by decide : ¬ (7 : J) < 6) h)
  · exact fun h => False.elim ((by decide : ¬ (7 : J) < 7) h)
  · exact fun _ => d78
theorem test8 : ∀ y : J, 8 < y → failure 8 y = 0 := by
  apply cases9
  · exact fun h => False.elim ((by decide : ¬ (8 : J) < 0) h)
  · exact fun h => False.elim ((by decide : ¬ (8 : J) < 1) h)
  · exact fun h => False.elim ((by decide : ¬ (8 : J) < 2) h)
  · exact fun h => False.elim ((by decide : ¬ (8 : J) < 3) h)
  · exact fun h => False.elim ((by decide : ¬ (8 : J) < 4) h)
  · exact fun h => False.elim ((by decide : ¬ (8 : J) < 5) h)
  · exact fun h => False.elim ((by decide : ¬ (8 : J) < 6) h)
  · exact fun h => False.elim ((by decide : ¬ (8 : J) < 7) h)
  · exact fun h => False.elim ((by decide : ¬ (8 : J) < 8) h)
theorem tested : ∀ x y : J, x < y → failure x y = 0 := by
  apply cases9
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4
  · exact test5
  · exact test6
  · exact test7
  · exact test8
end TriangleSenders.Rows
