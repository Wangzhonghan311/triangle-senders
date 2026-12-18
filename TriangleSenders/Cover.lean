module
public import TriangleSenders.Extension
@[expose] public section
noncomputable section
namespace TriangleSenders.Grid
open Bits Data Finset

theorem period_spec (n a i : ℕ) :
    Has i (period n a) ↔ i < 8192*2^n ∧ Has (i%8192) a := by
  induction n generalizing i with
  | zero =>
    simp only [period,has_and,has_full,Nat.pow_zero,Nat.mul_one]
    by_cases h : i < 8192
    · simp [Nat.mod_eq_of_lt h,h]
    simp [h]
  | succ n ih =>
    rw [period,has_or,ih,Nat.pow_succ,← Nat.mul_assoc]
    have h : Has i (period n a <<< (8192*2^n)) ↔
        8192*2^n ≤ i ∧ Has (i-8192*2^n) (period n a) := by simp [Has,Nat.testBit_shiftLeft]
    rw [h,ih]
    by_cases u : 8192 * 2^n ≤ i
    · have eq : (i-8192*2^n)%8192 = i%8192 := by
        calc
          _ = (i-8192*2^n + 8192*2^n)%8192 := (Nat.add_mul_mod_self_left _ _ _).symm
          _ = _ := by rw [Nat.sub_add_cancel u]
      rw [eq]
      simp [u, Nat.not_lt.mpr u,show i - 8192*2^n < 8192*2^n ↔ i < 8192*2^n*2 by omega]
    simp [u,show i < 8192*2^n by omega,show i < 8192*2^n*2 by omega]

def Rep (A : Reln J) : Prop :=
  ∃ j < 103164, ∃ e : J ≃ J, ∀ x y, A x y ↔ Has j (base (e x) (e y))

theorem has_rot {i : ℕ} (hi : i < 2^21) (x y : J) :
    Has i (rot x y) ↔ ∀ j : Fin 4,
      (Has i (relabel x.val j.val) ↔ y.val.testBit j.val = true) := by
  have u : Has i univMask := (has_full _ _).mpr hi
  rw [rot,has_all u]
  apply forall_congr'
  intro j
  cases h : y.val.testBit j.val <;> simp [has_neg u]

theorem rotate (i : ℕ) (hi : i < 2^21) (ok : Has i valid) :
    Rep (fun x y => Has i (ext x y)) := by
  classical
  have u : Has i univMask := (has_full _ _).mpr hi
  have found' := (has_and i _ _).mp (show Has i
    (valid &&& (allM univMask 9 (fun x => anyM 9 (rot x)))) by rw [found]; exact ok)
  have hmap := (has_all u _ _).mp found'.2
  choose p hp using fun x => (has_any _ _ _).mp (hmap x)
  have inj : Function.Injective p := by
    intro x y e
    by_contra n
    have d := (has_and i _ _).mp (show Has i (valid &&& (allM univMask 9 (fun x =>
      allM univMask 9 fun y => if x = y then univMask else diff x y))) by rw [distinct]; exact ok)
    have r := (has_all u _ _).mp ((has_all u _ _).mp d.2 x) y
    rw [ite_eq_right n,diff,has_any] at r
    obtain ⟨j,k⟩ := r
    apply (has_xor _ _ _).mp k
    rw [(has_rot hi _ _).mp (hp x) j,(has_rot hi _ _).mp (hp y) j,e]
  let perm := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨inj,rfl⟩)
  obtain ⟨r,hr,eq⟩ := target_is_row i hi
  refine ⟨r,hr,perm,?_⟩
  intro x y
  have unique {x z : J} (h : Has i (rot x z)) : z = p x := by
    have test : ∀ b c : J, (∀ j : Fin 4, (b.val.testBit j.val = true ↔ c.val.testBit j.val = true)) → b = c := by decide
    exact test z (p x) (fun j => ((has_rot hi _ _).mp h j).symm.trans ((has_rot hi _ _).mp (hp x) j))
  have ct : Has i (ext x y) ↔ Has i (mapped x y) := by
    by_contra h
    have d := (has_any i _ _).mpr (show ∃ z : J, Has i (ext x z ^^^ mapped x z) from
      ⟨y,(has_xor _ _ _).mpr h⟩)
    have e := (has_and i valid (consistent x)).mpr ⟨ok,d⟩
    rw [checked_map] at e
    exact has_zero _ e
  change Has i (ext x y) ↔ _; rw [ct,←eq]
  change Has i (mapped x y) ↔ Has i (routed (p x) (p y))
  simp only [mapped,has_any,has_and]
  constructor
  · rintro ⟨z,hz,w,hw,a⟩
    rwa [unique hz,unique hw] at a
  exact fun a => ⟨_,hp x,_,hp y,a⟩

set_option maxHeartbeats 0 in
theorem order : (full 103164 &&& (anyM 9 (fun x => full 103164 ^^^ anyM 9 (base x)))) &&&
    ((full 103164 ^^^ full 6431) ||| anyM 9 (base 8)) = 0 := by decide +kernel

theorem isoOrder {j : ℕ} (hj : j < 103164) {x : J} (iso : ∀ y, ¬Has j (base x y)) :
    j < 6431 ∧ ∀ y, ¬Has j (base 8 y) := by
  have u := (has_full j _).mpr hj
  have n : ¬Has j ((full 103164 ^^^ full 6431) ||| anyM 9 (base 8)) := by
    intro h
    apply has_zero j
    rw [← order,has_and,has_and]
    refine ⟨⟨u,?_⟩,h⟩
    apply (has_any _ _ _).mpr
    exact ⟨x,(has_neg u _).mpr (by simpa using iso)⟩
  simpa only [has_or,has_neg u,has_full,has_any,not_or,not_not,not_exists] using n

theorem edge_sym (x y : J) : base x y = base y x := by
  simp only [base,min_comm x.val y.val,max_comm x.val y.val]

theorem iso8 {A : Reln J} (r : Rep A) (v : J) (iso : ∀ y, ¬ A v y) :
    ∃ j < 6431, ∃ e : J ≃ J, e v = 8 ∧ ∀ x y, A x y ↔ Has j (base (e x) (e y)) := by
  obtain ⟨j,hj,e,h⟩ := r
  have n (y : J) : ¬ Has j (base (e v) y) := by
    obtain ⟨z,rfl⟩ := e.surjective y
    exact fun k => iso z ((h _ _).mpr k)
  obtain ⟨lt,t⟩ := isoOrder hj n
  let w := Equiv.swap (e v) 8
  have same (x y : J) : Has j (base (w x) y) ↔ Has j (base x y) := by
    by_cases a : x = e v
    · subst x; simp [w,n,t]
    by_cases b : x = 8
    · subst x; simp [w,n,t]
    rw [show w x = x from Equiv.swap_apply_of_ne_of_ne a b]
  refine ⟨j,lt,e.trans w,by simp [w],?_⟩
  intro x y
  change A x y ↔ Has j (base (w (e x)) (w (e y)))
  rw [same,edge_sym (e x),same,edge_sym (e y)]
  exact h x y

theorem add_back (A : Graph J) (v : J)
    (r : Rep (fun x y => x ≠ v ∧ y ≠ v ∧ A.adj x y)) : Rep A.adj := by
  obtain ⟨j,lt,e,ev,h⟩ := iso8 r v (by simp)
  let f (x : ℕ) := ∃ u : J, u.val = x ∧ A.adj v (e.symm u)
  let i := j + 8192 * encode 8 f
  obtain ⟨b,d⟩ := encode_spec 8 f
  have hi : i < 2^21 := by dsimp [i]; omega
  have mi : i % 8192 = j := by rw [show i = j + 8192*encode 8 f from rfl,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have di : i / 2^13 = encode 8 f := by
    change (j + 8192 * encode 8 f)/8192 = _
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (by omega),Nat.zero_add]
  have v8 : e.symm 8 = v := by rw [←ev,Equiv.symm_apply_apply]
  have newEdge (x : J) (h8 : x ≠ 8) :
      Has i (column 21 (13+x.val)) ↔ A.adj v (e.symm x) := by
    have hx : x.val < 8 := by
      have hv : x.val ≠ 8 := fun a => h8 (Fin.ext a)
      have xl : x.val < 9 := x.isLt
      omega
    rw [has_column _ _ _ (by omega),and_iff_right hi,Has,Nat.add_comm,Nat.testBit_add,di]
    rw [show (encode 8 f).testBit x.val = true ↔ f x.val from d _ hx]
    constructor
    · rintro ⟨u,eq,a⟩
      rwa [Fin.ext eq] at a
    exact fun a => ⟨_,rfl,a⟩
  have matchE (x y : J) : Has i (ext x y) ↔ A.adj (e.symm x) (e.symm y) := by
    rw [ext]
    split
    next eq => subst y; simp [A.loop]
    next ne =>
      split
      next eq => subst x; rw [newEdge _ (Ne.symm ne),v8]
      next nx =>
        split
        next eq => subst y; rw [newEdge _ nx,v8]; exact ⟨fun p => A.sym p,fun p => A.sym p⟩
        next ny =>
          rw [period_spec,mi,and_iff_right (show i < 8192*2^8 by omega)]
          have k := h (e.symm x) (e.symm y)
          rw [e.apply_symm_apply,e.apply_symm_apply] at k
          have nv (a : J) (na : a ≠ 8) : e.symm a ≠ v := fun p =>
            na (by rw [← e.apply_symm_apply a,p,ev])
          rw [←k,and_iff_right (nv _ nx),and_iff_right (nv _ ny)]
  have ok : Has i valid := by
    rw [valid,has_and,period_spec,mi,has_full,has_neg (show Has i univMask from (has_full _ _).mpr hi)]
    refine ⟨⟨by omega,lt⟩,?_⟩
    simp only [forbidden,has_any]
    rintro ⟨x,y,z,bad⟩
    split at bad
    · simp only [has_and,matchE] at bad
      obtain ⟨⟨⟨⟨⟨p,q⟩,r⟩,s⟩,t⟩,u⟩ := bad
      exact A.free p q r s t u
    exact has_zero _ bad
  obtain ⟨k,hk,g,p⟩ := rotate _ hi ok
  refine ⟨k,hk,e.trans g,fun x y => ?_⟩
  simpa only [e.symm_apply_apply,Equiv.trans_apply] using ((matchE (e x) (e y)).symm.trans (p _ _))

open scoped Classical
noncomputable def active (A : Graph J) := univ.filter fun x => ∃ y, A.adj x y

theorem exhaustive (A : Graph J) : Rep A.adj := by
  classical
  suffices ∀ n, ∀ g : Graph J, #(active g) = n → Rep g.adj from this _ A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g h
    by_cases non : (active g).Nonempty
    · obtain ⟨v,hv⟩ := non
      let B : Graph J := {
        adj := fun x y => x ≠ v ∧ y ≠ v ∧ g.adj x y
        sym := fun _ _ a => ⟨a.2.1,a.1,g.sym a.2.2⟩
        loop := fun x a => g.loop x a.2.2
        free := fun _ _ _ _ a b c d e f => g.free a.2.2 b.2.2 c.2.2 d.2.2 e.2.2 f.2.2 }
      have sub : active B ⊆ (active g).erase v := by
        intro x hx
        obtain ⟨y,hxy⟩ := (show ∃ y, B.adj x y by simpa [active] using hx)
        exact mem_erase.mpr ⟨hxy.1,mem_filter.mpr ⟨mem_univ _,y,hxy.2.2⟩⟩
      have lt := card_le_card sub
      have := card_erase_add_one hv
      exact add_back g v (ih _ (by omega) B rfl)
    · have zero : ∀ x y : J, ¬Has 0 (base x y) := by decide +kernel
      refine ⟨0, by decide, Equiv.refl _, fun x y => ?_⟩
      exact iff_of_false (fun a => non ⟨x,mem_filter.mpr ⟨mem_univ _,y,a⟩⟩) (zero x y)
end TriangleSenders.Grid
