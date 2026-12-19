import Mechanism.Trade
noncomputable section
namespace Trade

def groves (h k : ℝ → ℝ) : Rule where
  sale v c := c ≤ v
  pay v c := h c + if c ≤ v then c else 0
  receipt v c := (if c ≤ v then v else 0) - k v

def gap (h k : ℝ → ℝ) (v c : ℝ) := max (v - c) 0 - h c - k v

theorem accounting (h k : ℝ → ℝ) (v c : ℝ) :
    buyer (groves h k) v v c = max (v - c) 0 - h c ∧
    seller (groves h k) c v c = max (v - c) 0 - k v ∧
    (groves h k).receipt v c - (groves h k).pay v c = gap h k v c := by
  unfold buyer seller gap
  by_cases u : c ≤ v
  · simp only [groves, u, ↓reduceIte, max_eq_left (sub_nonneg.mpr u)]
    constructor <;> [ring; constructor <;> ring]
  · simp only [groves, u, ↓reduceIte, max_eq_right (sub_nonpos.mpr (le_of_not_ge u))]
    constructor <;> [ring; constructor <;> ring]

theorem truthful (h k : ℝ → ℝ) (v c x y : ℝ) :
    buyer (groves h k) v x c ≤ buyer (groves h k) v v c ∧
    seller (groves h k) c v y ≤ seller (groves h k) c v c := by
  rw [(accounting h k v c).1, (accounting h k v c).2.1]
  have l := le_max_left (v-c) 0
  have r := le_max_right (v-c) 0
  constructor
  · by_cases u : c ≤ x <;> simp only [buyer, groves, u, ↓reduceIte] <;> linarith
  · by_cases u : y ≤ v <;> simp only [seller, groves, u, ↓reduceIte] <;> linarith

def Box (T : Set ℝ) (D S e : ℝ) (h k : ℝ → ℝ) :=
  ∀ v ∈ T, ∀ c ∈ T, -e ≤ buyer (groves h k) v v c ∧
    -e ≤ seller (groves h k) c v c ∧ -S ≤ gap h k v c ∧ gap h k v c ≤ D

variable {M : ℝ} {T : Set ℝ}

theorem rectangle (h k : ℝ → ℝ) (hm : 0 ≤ M) :
    gap h k M 0 + gap h k 0 M - gap h k 0 0 - gap h k M M = M := by
  simp only [gap, sub_zero, sub_self, max_self, max_eq_left hm,
    max_eq_right (sub_nonpos.mpr hm)]
  ring

theorem grovesBox (hz : 0 ∈ T) (ht : M ∈ T) (hb : ∀ x ∈ T, 0 ≤ x ∧ x ≤ M)
    (D S e : ℝ) :
    (∃ h k, Box T D S e h k) ↔ M ≤ 2*(D+S) ∧ M ≤ D+2*e := by
  have hm := (hb M ht).1
  constructor
  · rintro ⟨h,k,H⟩
    obtain ⟨i,_,a,_⟩ := H 0 hz 0 hz
    obtain ⟨_,j,b,_⟩ := H M ht M ht
    have d := (H M ht 0 hz).2.2.2
    have f := (H 0 hz M ht).2.2.2
    constructor
    · linarith [rectangle h k hm]
    · rw [(accounting h k 0 0).1] at i
      rw [(accounting h k M M).2.1] at j
      simp only [gap,sub_self,sub_zero,max_self,max_eq_left hm] at i j d
      linarith
  · rintro ⟨a,b⟩
    refine ⟨fun c => (M-D-c)/2, fun v => (v-D)/2, ?_⟩
    intro v hv c hc
    obtain ⟨hv0,hv1⟩ := hb v hv
    obtain ⟨hc0,hc1⟩ := hb c hc
    rw [(accounting _ _ v c).1, (accounting _ _ v c).2.1]
    unfold gap
    rcases le_total 0 (v-c) with t|t
    · rw [max_eq_left t]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rw [max_eq_right t]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem pivot (hm : 0 ≤ M) (hb : ∀ x ∈ T, 0 ≤ x ∧ x ≤ M) :
    Feasible T T M (groves (fun _ => 0) (fun _ => 0)) ∧
    gap (fun _ => 0) (fun _ => 0) M 0 = M := by
  refine ⟨⟨fun v _ x _ c _ => (truthful _ _ v c x c).1,
    fun c _ y _ v _ => (truthful _ _ v c v y).2, ?_, ?_⟩, ?_⟩
  · intro v _ c _
    rw [(accounting _ _ v c).1, (accounting _ _ v c).2.1]
    simp
  · intro v hv c hc
    rw [(accounting _ _ v c).2.2]
    simp only [gap, sub_zero]
    exact max_le (by linarith [(hb v hv).2, (hb c hc).1]) hm
  · simp [gap, max_eq_left hm]
end Trade
