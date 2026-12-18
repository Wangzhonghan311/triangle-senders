module
public import TriangleSenders.Delete
@[expose] public section
namespace TriangleSenders.Bits

abbrev Mask := Nat
abbrev Has (i a : ℕ) := Nat.testBit a i = true

def full (n : ℕ) : Mask := 2 ^ n - 1
def anyM : (n : ℕ) → (Fin n → Mask) → Mask
  | 0, _ => 0
  | n+1, f => f 0 ||| anyM n (fun i => f i.succ)

def allM (U : Mask) (n : ℕ) (f : Fin n → Mask) : Mask :=
  U ^^^ anyM n (fun i => U ^^^ f i)

@[simp] theorem has_or (i a b : ℕ) : Has i (a ||| b) ↔ Has i a ∨ Has i b := by
  simp [Has,Nat.testBit_or]
@[simp] theorem has_and (i a b : ℕ) : Has i (a &&& b) ↔ Has i a ∧ Has i b := by
  simp [Has,Nat.testBit_and]
@[simp] theorem has_zero (i : ℕ) : ¬Has i 0 := by simp [Has]
@[simp] theorem has_full (i n : ℕ) : Has i (full n) ↔ i < n := by
  simp [Has,full,Nat.testBit_two_pow_sub_one]
theorem has_neg {i U : ℕ} (h : Has i U) (a : ℕ) : Has i (U ^^^ a) ↔ ¬Has i a := by
  simp [Has] at *
  simp [h]
theorem has_xor (i a b : ℕ) : Has i (a ^^^ b) ↔ ¬(Has i a ↔ Has i b) := by
  unfold Has
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

@[simp] theorem has_any (i n : ℕ) (f : Fin n → Mask) : Has i (anyM n f) ↔ ∃ j, Has i (f j) := by
  induction n with
  | zero => simp [anyM]
  | succ n ih => rw [anyM,has_or,ih,Fin.exists_fin_succ]

theorem has_all {i U : ℕ} (h : Has i U) (n : ℕ) (f : Fin n → Mask) :
    Has i (allM U n f) ↔ ∀ j, Has i (f j) := by
  simp [allM,has_neg h]

def choices : (n : ℕ) → (ℕ → Mask) → Mask
  | 0,_ => 0
  | n+1,f => choices n f ||| f n
@[simp] theorem has_choices (i n : ℕ) (f : ℕ → Mask) :
    Has i (choices n f) ↔ ∃ j < n, Has i (f j) := by
  induction n with
  | zero => simp [choices]
  | succ n ih =>
    rw [choices,has_or,ih]
    constructor
    · rintro (⟨j,hj,e⟩|e)
      · exact ⟨j,by omega,e⟩
      exact ⟨n,by omega,e⟩
    · rintro ⟨j,hj,e⟩
      by_cases h : j = n
      · subst j; exact .inr e
      exact .inl ⟨j,by omega,e⟩

/-- Bit i in this mask is digit j of i. -/
def column : ℕ → ℕ → Mask
  | 0,_ => 0
  | n+1,j => if j = n then full (2^n) <<< (2^n)
    else column n j ||| (column n j <<< (2^n))

theorem has_column (n j i : ℕ) (hj : j < n) :
    Has i (column n j) ↔ i < 2^n ∧ Has j i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [column, Nat.pow_succ]
    have shift (a : ℕ) : Has i (a <<< (2^n)) ↔ 2^n ≤ i ∧ Has (i - 2^n) a := by
      simp [Has,Nat.testBit_shiftLeft]
    split
    next e =>
      subst j
      rw [shift, has_full]
      have pow : 0 < (2:ℕ)^n := Nat.two_pow_pos _
      have dig (h : i < 2 ^ n * 2) : Has n i ↔ 2^n ≤ i := by
        rw [Has,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
        by_cases s : i < 2^n
        · rw [Nat.div_eq_of_lt s]; omega
        have q : i / 2^n = 1 := (Nat.div_eq_of_lt_le (by simpa using Nat.le_of_not_gt s)
          (by simpa [Nat.mul_comm] using h))
        rw [q]; omega
      by_cases k : i < 2^n * 2
      · rw [dig k]; omega
      omega
    next e =>
      have jn : j < n := by omega
      rw [has_or,shift,ih i jn,ih _ jn]
      by_cases k : i < 2^n
      · simp [k,Nat.not_le.mpr k,show i < 2^n * 2 by omega]
      by_cases h : i < 2^n * 2
      · have m : i % 2^n = i - 2^n := by
          rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
        have eq : Has j (i - 2^n) ↔ Has j i := by
          rw [←m]; simp [Has,Nat.testBit_mod_two_pow,jn]
        rw [eq]; simp [h,k,show 2^n ≤ i by omega,show i-2^n < 2^n by omega]
      simp [k,h,show ¬ i-2^n < 2^n by omega]

noncomputable def encode : ℕ → (ℕ → Prop) → ℕ := by
  classical
  exact Nat.rec (fun _ => 0) fun _ prev f => 2 * prev (fun i => f (i+1)) + if f 0 then 1 else 0

theorem encode_spec (n : ℕ) (f : ℕ → Prop) :
    encode n f < 2^n ∧ ∀ j < n, Has j (encode n f) ↔ f j := by
  classical
  induction n generalizing f with
  | zero => simp [encode]
  | succ n ih =>
    obtain ⟨lt,eq⟩ := ih (fun i => f (i+1))
    have e : encode (n+1) f = 2 * encode n (fun i => f (i+1)) + if f 0 then 1 else 0 := rfl
    rw [e, Nat.pow_succ]
    constructor
    · split <;> omega
    intro j hj
    cases j with
    | zero =>
      simp only [Has,Nat.testBit_zero,decide_eq_true_eq]
      by_cases h : f 0 <;> simp [h]
    | succ j =>
      rw [Has,Nat.testBit_succ]
      have h (x : ℕ) : (2*x + if f 0 then 1 else 0) / 2 = x := by split <;> omega
      rw [h]; exact eq j (by omega)
end TriangleSenders.Bits
