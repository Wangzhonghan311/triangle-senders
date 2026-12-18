module
public import TriangleSenders.Links
@[expose] public section
namespace TriangleSenders
noncomputable section
open Finset
open scoped Classical
variable {V : Type} [Fintype V] (G : Graph V) {O : Finset V} {n : ℕ} (e : O ↪ Fin n)

def pad (x y : Fin n) := ∃ a b : O, e a = x ∧ e b = y ∧ G.adj a b

omit [Fintype V] in
lemma pad_iff (x y : O) : pad G e (e x) (e y) ↔ G.adj x y := by
  constructor
  · rintro ⟨a,b,u,v,h⟩
    rw [e.injective u,e.injective v] at h
    exact h
  exact fun h => ⟨_,_,rfl,rfl,h⟩

omit [Fintype V] in
lemma pad_sym {x y : Fin n} (h : pad G e x y) : pad G e y x := by
  obtain ⟨a,b,u,v,h⟩ := h
  exact ⟨_,_,v,u,G.sym h⟩

omit [Fintype V] in
lemma pad_ne {x y : Fin n} (h : pad G e x y) : x ≠ y := by
  obtain ⟨a,b,rfl,rfl,h⟩ := h
  exact fun eq => G.ne h (congrArg Subtype.val (e.injective eq))

lemma allCuts : Cuts G := by
  intro v hv
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(nbr G v) ≤ Fintype.card (Fin 7) by rw [Fintype.card_coe,Fintype.card_fin]; exact hv)
  have t : ∀ ⦃x y z⦄, pad G s x y → pad G s x z → pad G s y z → False := by
    rintro _ _ _ ⟨a,b,rfl,rfl,h⟩ ⟨c,d,u,rfl,i⟩ j
    rw [s.injective u] at i
    exact G.free ((mem_nbr G).mp a.2) ((mem_nbr G).mp b.2) ((mem_nbr G).mp d.2)
      h i ((pad_iff G s _ _).mp j)
  obtain ⟨m,k⟩ := Links.cut _ (fun _ _ => pad_sym G s) (fun _ h => pad_ne G s h rfl) t
  refine ⟨fun x => if h : x ∈ nbr G v then m (s ⟨x,h⟩) else False,?_⟩
  intro x y vx vy xy p z w vz vw zw q
  have hx := (mem_nbr G).mpr vx
  have hy := (mem_nbr G).mpr vy
  have hz := (mem_nbr G).mpr vz
  have hw := (mem_nbr G).mpr vw
  simp only [dite_eq_left hx,dite_eq_left hy] at p
  simp only [dite_eq_left hz,dite_eq_left hw] at q
  have r := k _ _ ((pad_iff G s ⟨x,hx⟩ ⟨y,hy⟩).mpr xy) p _ _
    ((pad_iff G s ⟨z,hz⟩ ⟨w,hw⟩).mpr zw) q
  simpa using r
end
end TriangleSenders
