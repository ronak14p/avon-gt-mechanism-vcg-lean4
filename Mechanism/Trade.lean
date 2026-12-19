import Mechanism.Basic
noncomputable section
open Classical
namespace Trade
structure Rule where
  sale : ℝ → ℝ → Prop
  pay : ℝ → ℝ → ℝ
  receipt : ℝ → ℝ → ℝ

def buyer (m : Rule) (v x c : ℝ) := (if m.sale x c then v else 0) - m.pay x c
def seller (m : Rule) (c v y : ℝ) := m.receipt v y - (if m.sale v y then c else 0)

structure Feasible (V C : Set ℝ) (D : ℝ) (m : Rule) : Prop where
  bic : ∀ v ∈ V, ∀ x ∈ V, ∀ c ∈ C, buyer m v x c ≤ buyer m v v c
  sic : ∀ c ∈ C, ∀ y ∈ C, ∀ v ∈ V, seller m c v y ≤ seller m c v c
  ir : ∀ v ∈ V, ∀ c ∈ C, 0 ≤ buyer m v v c ∧ 0 ≤ seller m c v c
  cap : ∀ v ∈ V, ∀ c ∈ C, m.receipt v c - m.pay v c ≤ D

variable {V C : Set ℝ} {D v w c d : ℝ} {m : Rule}

theorem crossing (hm : Feasible V C D m) (hD : 0 ≤ D)
    (hv : v ∈ V) (hc : c ∈ C) (hw : w ∈ V) (hd : d ∈ C)
    (hvc : c ≤ v) (hwd : d ≤ w) (s : m.sale v c) (t : m.sale w d) :
    d - v ≤ D := by
  have h := hm.bic w hw v hv c hc
  have k := hm.sic c hc d hd w hw
  have i := (hm.ir v hv c hc).1
  have j := (hm.ir w hw d hd).2
  have b := hm.cap w hw c hc
  by_cases z : m.sale w c
  · simp only [buyer, seller, if_pos s, if_pos t, if_pos z] at h k i j
    linarith
  · simp only [buyer, seller, if_pos s, if_pos t, if_neg z] at h k i j
    linarith

def hit (a b v c : ℝ) := a ≤ v ∧ c ≤ b ∧ c ≤ v

def band (a b : ℝ) : Rule where
  sale v c := hit a b v c
  pay v c := if hit a b v c then max a c else 0
  receipt v c := if hit a b v c then min b v else 0

theorem bandFeasible (V C : Set ℝ) (a b : ℝ) (hD : 0 ≤ D) (h : b - a ≤ D) :
    Feasible V C D (band a b) := by
  constructor
  · intro v _ x _ c _
    simp only [buyer, band]
    by_cases u : hit a b x c <;> by_cases t : hit a b v c <;> simp only [u, t, ↓reduceIte]
    · exact le_rfl
    · have : v ≤ max a c := by
        by_contra! g
        exact t ⟨(max_lt_iff.mp g).1.le, u.2.1, (max_lt_iff.mp g).2.le⟩
      linarith
    · linarith [max_le t.1 t.2.2]
    · exact le_rfl
  · intro c _ y _ v _
    simp only [seller, band]
    by_cases u : hit a b v y <;> by_cases t : hit a b v c <;> simp only [u, t, ↓reduceIte]
    · exact le_rfl
    · have : min b v ≤ c := by
        by_contra! g
        exact t ⟨u.1, (lt_min_iff.mp g).1.le, (lt_min_iff.mp g).2.le⟩
      linarith
    · linarith [le_min t.2.1 t.2.2]
    · exact le_rfl
  · intro v _ c _
    simp only [buyer, seller, band]
    by_cases t : hit a b v c <;> simp only [t, ↓reduceIte]
    · exact ⟨sub_nonneg.mpr (max_le t.1 t.2.2), sub_nonneg.mpr (le_min t.2.1 t.2.2)⟩
    · simp
  · intro v _ c _
    simp only [band]
    split_ifs
    · linarith [min_le_left b v, le_max_left a c]
    · linarith

def Valid (V C : Set ℝ) (E : ℝ → ℝ → Prop) :=
  ∀ v c, E v c → v ∈ V ∧ c ∈ C ∧ c ≤ v

theorem cover (E : ℝ → ℝ → Prop) (he : Valid V C E) (hD : 0 ≤ D) :
    (∃ m : Rule, Feasible V C D m ∧ ∀ v c, E v c → m.sale v c) ↔
    ∀ v c w d, E v c → E w d → d - v ≤ D := by
  constructor
  · rintro ⟨m, hm, hs⟩ v c w d s t
    obtain ⟨hv,hc,hvc⟩ := he v c s
    obtain ⟨hw,hd,hwd⟩ := he w d t
    exact crossing hm hD hv hc hw hd hvc hwd (hs v c s) (hs w d t)
  · intro h
    let S := {x | ∃ y, E x y}
    refine ⟨band (sInf S) (sInf S + D), bandFeasible V C _ _ hD (by linarith), ?_⟩
    intro v c s
    have low : c - D ∈ lowerBounds S := by
      rintro x ⟨y,t⟩
      linarith [h x y v c t s]
    have mem : v ∈ S := ⟨c,s⟩
    exact ⟨csInf_le ⟨_,low⟩ mem, by linarith [le_csInf ⟨v,mem⟩ low], (he v c s).2.2⟩

def Grid (M : ℕ) : Set ℝ := {x | ∃ i : ℕ, i ≤ M ∧ x = i}

def LossCap (M L : ℕ) (m : Rule) :=
  ∀ v ∈ Grid M, ∀ c ∈ Grid M, (if m.sale v c then v - c else 0) + L ≥ max (v - c) 0

theorem gridFrontier (M L : ℕ) (hD : 0 ≤ D) :
    (∃ m, Feasible (Grid M) (Grid M) D m ∧ LossCap M L m) ↔
    (M : ℝ) ≤ D + 2 * L + 2 := by
  constructor
  · rintro ⟨m,hm,hl⟩
    by_cases h : L + 1 ≤ M
    · have h0 : (0 : ℝ) ∈ Grid M := ⟨0, Nat.zero_le _, by simp⟩
      have hM : (M : ℝ) ∈ Grid M := ⟨M, le_rfl, rfl⟩
      have ha : (L : ℝ) + 1 ∈ Grid M := ⟨L+1,h,by simp⟩
      have hb : (M : ℝ) - (L + 1) ∈ Grid M :=
        ⟨M-(L+1),Nat.sub_le _ _,by rw [Nat.cast_sub h]; simp⟩
      have s : m.sale (L+1) 0 := by
        by_contra k
        have u := hl _ ha _ h0
        rw [if_neg k] at u
        linarith [le_max_left ((L:ℝ)+1-0) 0]
      have t : m.sale M (M-(L+1)) := by
        by_contra k
        have u := hl _ hM _ hb
        rw [if_neg k] at u
        linarith [le_max_left ((M:ℝ)-(M-(L+1))) 0]
      have hn : (0:ℝ) ≤ L := by positivity
      linarith [crossing hm hD ha h0 hM hb (by linarith) (by linarith) s t]
    · have : (M:ℝ) ≤ L := by exact_mod_cast Nat.le_of_lt_succ (Nat.lt_of_not_ge h)
      linarith [Nat.cast_nonneg (α := ℝ) L]
  · intro h
    refine ⟨band (L+1) (M-(L+1)), bandFeasible _ _ _ _ hD (by linarith), ?_⟩
    rintro v ⟨i,hi,rfl⟩ c ⟨j,hj,rfl⟩
    have n : (0:ℝ) ≤ L := by positivity
    simp only [band]
    by_cases u : hit (L+1) (M-(L+1)) i j <;> simp only [u, ↓reduceIte]
    · exact max_le (by linarith) (by linarith [u.2.2])
    · have t : i ≤ j + L := by
        by_contra! k
        have a : L+1 ≤ i := by omega
        have b : j + (L+1) ≤ M := by omega
        have z : j ≤ i := by omega
        apply u
        refine ⟨by exact_mod_cast a, le_sub_iff_add_le.mpr (by exact_mod_cast b), by exact_mod_cast z⟩
      have : (i:ℝ) ≤ j + (L:ℝ) := by exact_mod_cast t
      exact max_le (by linarith) (by linarith)

theorem impossible (M : ℕ) (h : 3 ≤ M) :
    ¬ ∃ m, Feasible (Grid M) (Grid M) 0 m ∧ LossCap M 0 m := by
  rw [gridFrontier M 0 le_rfl]
  have : (3:ℝ) ≤ M := by exact_mod_cast h
  norm_num
  linarith
end Trade
