import Mechanism.Basic
namespace Reserve
-- Values and money are scaled by three in the utility ledger.
def revenue (r x y : ℕ) := if r ≤ x then max r y else 0
def rebates (r x y z : ℕ) := revenue r y z + revenue r x z + revenue r x y

def loss (r x y z : ℕ) : ℤ :=
  (if x < r then 3 * (x:ℤ) else 0) + 3 * (revenue r x y : ℤ) - rebates r x y z

def bound (M r : ℕ) : ℤ :=
  max (3 * (r:ℤ) - 3) (max (r:ℤ) (2*((M:ℤ)-r)))

theorem floorRevenue (r y z : ℕ) (hy : z ≤ y) :
    IsLeast {p | ∃ x : ℕ, p = revenue r (max x y) (max (min x y) z)}
      (revenue r y z) := by
  constructor
  · exact ⟨0, by simp⟩
  · rintro p ⟨x,rfl⟩
    unfold revenue
    split_ifs <;> omega

theorem incentive (v p b : ℕ) (win dev : Prop) [Decidable win] [Decidable dev]
    (above : win → p ≤ v) (below : ¬win → v ≤ p) :
    (if dev then 3*((v:ℤ)-p) else 0) + b ≤ (if win then 3*((v:ℤ)-p) else 0) + b ∧
    0 ≤ (if win then 3*((v:ℤ)-p) else 0) + b := by
  by_cases h : win
  · have := above h
    simp only [if_pos h]
    split_ifs <;> omega
  · have := below h
    simp only [if_neg h]
    split_ifs <;> omega

theorem balance (r x y z : ℕ) (hx : y ≤ x) (hy : z ≤ y) :
    rebates r x y z ≤ 3 * revenue r x y := by
  unfold rebates revenue
  split_ifs <;> omega

theorem sharp (M r : ℕ) (hr : r ≤ M) :
    IsGreatest {l | ∃ x y z, x ≤ M ∧ y ≤ x ∧ z ≤ y ∧ l = loss r x y z} (bound M r) := by
  constructor
  · unfold bound
    by_cases a : 3*(r:ℤ)-3 ≤ max (r:ℤ) (2*((M:ℤ)-r))
    · rw [max_eq_right a]
      rcases le_total (r:ℤ) (2*((M:ℤ)-r)) with b|b
      · rw [max_eq_right b]
        refine ⟨M,M,0,le_rfl,le_rfl,Nat.zero_le _,?_⟩
        unfold loss rebates revenue
        split_ifs <;> omega
      · rw [max_eq_left b]
        refine ⟨M,0,0,le_rfl,Nat.zero_le _,le_rfl,?_⟩
        unfold loss rebates revenue
        split_ifs <;> omega
    · rw [max_eq_left (le_of_not_ge a)]
      refine ⟨r-1,0,0,by omega,Nat.zero_le _,le_rfl,?_⟩
      unfold loss rebates revenue
      split_ifs <;> omega
  · rintro l ⟨x,y,z,hx,hy,hz,rfl⟩
    unfold loss rebates revenue bound
    split_ifs <;> omega

def optimal (M : ℕ) := (2*M+4)/5

theorem minimax (M : ℕ) : optimal M ≤ M ∧ ∀ r ≤ M, bound M (optimal M) ≤ bound M r := by
  unfold optimal bound
  constructor
  · omega
  · intro r hr
    omega
end Reserve

namespace Reserve
open Classical

def Wins (r u v : ℕ) (priority : Prop) :=
  max r u < v ∨ (max r u = v ∧ priority)

noncomputable def payoff (r u w v x : ℕ) (priority : Prop) : ℤ :=
  (if Wins r u x priority then 3*((v:ℤ)-max r u) else 0) + revenue r u w

theorem auctionDSIC (r u w v x : ℕ) (priority : Prop) :
    payoff r u w v x priority ≤ payoff r u w v v priority ∧
      0 ≤ payoff r u w v v priority := by
  unfold payoff
  apply incentive
  · rintro (h|⟨h,_⟩)
    · exact h.le
    · exact h.le
  · intro h
    exact le_of_not_gt (fun k => h (Or.inl k))
end Reserve
