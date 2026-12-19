import Mechanism.Trade
noncomputable section
open Classical Finset
namespace Trade

variable {V C : Set ℝ} {E : ℝ → ℝ → Prop} {D : ℝ} {q : ℝ → ℝ → ℕ} {N : ℕ}

inductive Chain (E : ℝ → ℝ → Prop) (D : ℝ) (q : ℝ → ℝ → ℕ) : ℝ → ℕ → Prop
  | empty (x : ℝ) : Chain E D q x 0
  | push {x v c : ℝ} {n : ℕ} (prev : Chain E D q x n) (e : E v c)
      (sep : x < c - D) : Chain E D q v (n + q v c)

def Served (N : ℕ) (m : ℕ → Rule) (v c : ℝ) :=
  (range N).filter (fun i => (m i).sale v c)

def Lottery (V C : Set ℝ) (E : ℝ → ℝ → Prop) (D : ℝ) (q : ℝ → ℝ → ℕ)
    (N : ℕ) (m : ℕ → Rule) :=
  (∀ i < N, Feasible V C D (m i)) ∧ ∀ v c, E v c → q v c ≤ (Served N m v c).card

def Before (E : ℝ → ℝ → Prop) (N : ℕ) (m : ℕ → Rule) (x : ℝ) :=
  (range N).filter (fun i => ∃ v c, E v c ∧ v ≤ x ∧ (m i).sale v c)

theorem packing {m : ℕ → Rule} (hm : Lottery V C E D q N m)
    (he : Valid V C E) (hd : 0 ≤ D) {x : ℝ} {n : ℕ} (ch : Chain E D q x n) :
    n ≤ (Before E N m x).card := by
  induction ch with
  | empty => exact Nat.zero_le _
  | @push x v c n _ e sep ih =>
    obtain ⟨hv,hc,hcv⟩ := he v c e
    have dis : Disjoint (Before E N m x) (Served N m v c) := by
      apply disjoint_left.mpr
      intro i hi si
      obtain ⟨hi',a,b,f,ax,s⟩ := mem_filter.mp hi
      obtain ⟨ha,hb,hba⟩ := he a b f
      have h := crossing (hm.1 i (mem_range.mp hi')) hd ha hb hv hc hba hcv s
        (mem_filter.mp si).2
      linarith
    refine le_trans (Nat.add_le_add ih (hm.2 v c e)) ?_
    rw [← card_union_of_disjoint dis]
    apply card_le_card
    intro i hi
    rcases mem_union.mp hi with a|a
    · obtain ⟨b,w,d,f,wx,s⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨b,w,d,f,by linarith,s⟩
    · obtain ⟨b,s⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨b,v,c,e,le_rfl,s⟩

def price (E : ℝ → ℝ → Prop) (D : ℝ) (q : ℝ → ℝ → ℕ) (i : ℕ) :=
  sInf {x | ∃ n, Chain E D q x n ∧ i < n}

theorem realize (he : Valid V C E) (hd : 0 ≤ D)
    (bound : ∀ x n, Chain E D q x n → n ≤ N) :
    Lottery V C E D q N (fun i => band (price E D q i) (price E D q i + D)) := by
  refine ⟨fun i _ => bandFeasible _ _ _ _ hd (by linarith), ?_⟩
  intro v c e
  let P := fun n => ∃ x, Chain E D q x n ∧ x < c - D
  let k := Nat.findGreatest P N
  have z : P 0 := ⟨c-D-1,.empty _,by linarith⟩
  obtain ⟨x,hx,lt⟩ : P k := Nat.findGreatest_spec (Nat.zero_le N) z
  have h := hx.push e lt
  have hk := bound v _ h
  rw [← card_range (q v c)]
  refine card_le_card_of_injOn (fun j => k + j) ?_ ?_
  · intro j hj
    have hj' := mem_range.mp hj
    let S := {y | ∃ n, Chain E D q y n ∧ k + j < n}
    have mem : v ∈ S := ⟨_,h,by omega⟩
    have low : c - D ∈ lowerBounds S := by
      rintro y ⟨n,hy,hn⟩
      by_contra! u
      have t : n ≤ k := Nat.le_findGreatest (bound y n hy) (show P n from ⟨y,hy,u⟩)
      omega
    have l : c - D ≤ price E D q (k+j) := le_csInf ⟨v,mem⟩ low
    have r : price E D q (k+j) ≤ v := csInf_le ⟨_,low⟩ mem
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),r,by dsimp; linarith,(he v c e).2.2⟩
  · intro i _ j _ eq
    exact Nat.add_left_cancel eq

theorem tickets (he : Valid V C E) (hd : 0 ≤ D) :
    (∃ m, Lottery V C E D q N m) ↔ ∀ x n, Chain E D q x n → n ≤ N := by
  constructor
  · rintro ⟨m,hm⟩ x n h
    have h' := le_trans (packing hm he hd h) (card_le_card (filter_subset _ _))
    simpa using h'
  · exact fun h => ⟨_,realize he hd h⟩
end Trade
