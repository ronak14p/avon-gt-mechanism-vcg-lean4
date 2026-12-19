import Mechanism.Tickets
noncomputable section
open Classical Finset
namespace Trade

-- Missed positive gains. A harmful trade would add a nonnegative loss elsewhere.
def Risk (M N : ℕ) (L : ℝ) (m : ℕ → Rule) :=
  ∀ v c : ℕ, c ≤ v → v ≤ M →
    ((v:ℝ)-c) * ((N:ℝ) - (Served N m v c).card) ≤ N * L

def uniformBand (d i : ℕ) := band ((i:ℝ)+1) ((i:ℝ)+1+d)

theorem hits (K d v c : ℕ) (cv : c ≤ v) (vm : v ≤ K + d + 1) :
    min K (v-c) ≤ (Served K (uniformBand d) v c).card := by
  rw [← card_range (min K (v-c))]
  refine card_le_card_of_injOn (fun j => c-(d+1)+j) ?_ ?_
  · intro j hj
    have h := mem_range.mp hj
    let i := c-(d+1)+j
    have a : i + 1 ≤ v := by dsimp [i]; omega
    have b : c ≤ i + 1 + d := by dsimp [i]; omega
    have t : i < K := by dsimp [i]; omega
    apply mem_filter.mpr
    refine ⟨mem_range.mpr t, ?_⟩
    change (i:ℝ)+1 ≤ v ∧ (c:ℝ) ≤ i+1+(d:ℝ) ∧ (c:ℝ) ≤ v
    exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast cv⟩
  · intro i _ j _ e
    exact Nat.add_left_cancel e

theorem uniformRisk (a b d : ℕ) (adj : b ≤ a+1) (ab : a ≤ b)
    (L : ℝ) (h : (a:ℝ)*b ≤ (a+b:ℕ)*L) :
    Risk (a+b+d+1) (a+b) L (uniformBand d) := by
  intro v c cv vm
  have u := hits (a+b) d v c cv vm
  have g : (0:ℝ) ≤ (v:ℝ)-c := sub_nonneg.mpr (by exact_mod_cast cv)
  apply le_trans _ h
  by_cases t : a+b ≤ v-c
  · rw [min_eq_left t] at u
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos g (sub_nonpos.mpr (by exact_mod_cast u)))
      (by positivity)
  · rw [min_eq_right (le_of_not_ge t)] at u
    have w := (Nat.cast_le (α := ℝ)).mpr u
    rw [Nat.cast_sub cv] at w
    rw [Nat.cast_add]
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left w ((a:ℝ)+b)) g)
    have s : 0 ≤ ((v:ℝ)-c-a) * ((v:ℝ)-c-b) := by
      by_cases l : v ≤ c+a
      · have t1 : (v:ℝ) ≤ c+(a:ℝ) := by exact_mod_cast l
        have t2 : (a:ℝ) ≤ b := by exact_mod_cast ab
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have t1 : c+b ≤ v := by omega
        have t2 : (c:ℝ)+b ≤ v := by exact_mod_cast t1
        have t3 : (a:ℝ) ≤ b := by exact_mod_cast ab
        exact mul_nonneg (by linarith) (by linarith)
    linarith

theorem pairRisk (a b d N : ℕ) (D L : ℝ) (pos : 0 < N) (hd : 0 ≤ D)
    (lt : D < (d:ℝ)+1) (m : ℕ → Rule)
    (hm : ∀ i < N, Feasible (Grid (a+b+d+1)) (Grid (a+b+d+1)) D (m i))
    (hl : Risk (a+b+d+1) N L m) :
    (a:ℝ)*b ≤ (a+b:ℕ)*L := by
  let M := a+b+d+1
  let c := a+d+1
  have ha : (a:ℝ) ∈ Grid M := ⟨a,by dsimp [M]; omega,rfl⟩
  have hz : ((0:ℕ):ℝ) ∈ Grid M := ⟨0,Nat.zero_le _,rfl⟩
  have ht : (M:ℝ) ∈ Grid M := ⟨M,le_rfl,rfl⟩
  have cm : c ≤ M := by dsimp [M,c]; omega
  have hc : (c:ℝ) ∈ Grid M := ⟨c,cm,rfl⟩
  have dis : Disjoint (Served N m a (0:ℕ)) (Served N m M c) := by
    apply disjoint_left.mpr
    intro i hi si
    have h := crossing (hm i (mem_range.mp (mem_filter.mp hi).1)) hd ha hz ht hc
      (by exact_mod_cast Nat.zero_le a) (by exact_mod_cast cm)
      (mem_filter.mp hi).2 (mem_filter.mp si).2
    simp only [c,Nat.cast_add,Nat.cast_one] at h
    linarith
  have cnt : (Served N m a (0:ℕ)).card + (Served N m M c).card ≤ N := by
    rw [← card_union_of_disjoint dis]
    exact le_trans (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _)))
      (le_of_eq (card_range _))
  have t := (Nat.cast_le (α := ℝ)).mpr cnt
  rw [Nat.cast_add,Nat.cast_zero] at t
  have p := hl a 0 (Nat.zero_le _) (by omega)
  have q := hl M c cm le_rfl
  have eq : (M:ℝ) - c = b := by simp only [M,c,Nat.cast_add]; ring
  rw [eq] at q
  rw [Nat.cast_zero,sub_zero] at p
  rw [Nat.cast_add]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by positivity)
  linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ (a:ℝ)*b by positivity),
    mul_le_mul_of_nonneg_left p (show 0 ≤ (b:ℝ) by positivity),
    mul_le_mul_of_nonneg_left q (show 0 ≤ (a:ℝ) by positivity)]

theorem minimaxRisk (a b d : ℕ) (ab : a ≤ b) (adj : b ≤ a+1) (pos : 0 < a+b)
    (D L : ℝ) (hd : (d:ℝ) ≤ D) (lt : D < (d:ℝ)+1) :
    (∃ N : ℕ, 0 < N ∧ ∃ m, (∀ i < N, Feasible (Grid (a+b+d+1)) (Grid (a+b+d+1)) D (m i)) ∧
       Risk (a+b+d+1) N L m) ↔ (a:ℝ)*b ≤ (a+b:ℕ)*L := by
  have hn : 0 ≤ D := le_trans (by positivity) hd
  constructor
  · rintro ⟨N,hN,m,hm,hl⟩
    exact pairRisk a b d N D L hN hn lt m hm hl
  · intro h
    exact ⟨_,pos,uniformBand d, fun i _ => bandFeasible _ _ _ _ hn (by linarith),
      uniformRisk a b d adj ab L h⟩
end Trade

noncomputable section
namespace Trade

def TotalRisk (M N : ℕ) (L : ℝ) (m : ℕ → Rule) :=
  ∀ v c : ℕ, v ≤ M → c ≤ M →
    (N:ℝ) * max ((v:ℝ)-c) 0 - ((v:ℝ)-c) * (Served N m v c).card ≤ N * L

theorem totalMinimax (a b d : ℕ) (ab : a ≤ b) (adj : b ≤ a+1) (pos : 0 < a+b)
    (D L : ℝ) (hd : (d:ℝ) ≤ D) (lt : D < (d:ℝ)+1) :
    (∃ N : ℕ, 0 < N ∧ ∃ m, (∀ i < N, Feasible (Grid (a+b+d+1)) (Grid (a+b+d+1)) D (m i)) ∧
       TotalRisk (a+b+d+1) N L m) ↔ (a:ℝ)*b ≤ (a+b:ℕ)*L := by
  have hn : 0 ≤ D := le_trans (by positivity) hd
  constructor
  · rintro ⟨N,hN,m,hm,hl⟩
    apply pairRisk a b d N D L hN hn lt m hm
    intro v c cv vm
    have t := hl v c vm (le_trans cv vm)
    rw [max_eq_left (sub_nonneg.mpr (by exact_mod_cast cv))] at t
    linarith
  · intro h
    refine ⟨_,pos,uniformBand d, fun i _ => bandFeasible _ _ _ _ hn (by linarith),?_⟩
    intro v c vm _
    rcases le_or_gt c v with cv|cv
    · rw [max_eq_left (sub_nonneg.mpr (by exact_mod_cast cv))]
      linarith [uniformRisk a b d adj ab L h v c cv vm]
    · have empty : Served (a+b) (uniformBand d) v c = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have t : (c:ℝ) ≤ v := (Finset.mem_filter.mp hi).2.2.2
        exact (not_le.mpr cv) (by exact_mod_cast t)
      rw [max_eq_right (sub_nonpos.mpr (by exact_mod_cast cv.le)),empty]
      simpa using le_trans (show (0:ℝ) ≤ (a:ℝ)*b by positivity) h
end Trade
