import Mechanism.Basic
noncomputable section
namespace Menu
variable {T X : Type} (U : T → X → ℝ) (f : T → X)

def DSIC (p : T → ℝ) := ∀ x y, U y (f x) - p x ≤ U y (f y) - p y
def IR (p : T → ℝ) := ∀ y, 0 ≤ U y (f y) - p y
def edge (x y : T) := U y (f y) - U y (f x)

inductive Walk (x : T) : T → ℝ → Prop
  | nil : Walk x x 0
  | step {y : T} {r : ℝ} (h : Walk x y r) (z : T) : Walk x z (r + edge U f y z)

def Cyclic := ∀ x r, Walk U f x x r → 0 ≤ r
def dist (x y : T) := sInf {r | Walk U f x y r}

variable {U f}
theorem pathBound {p : T → ℝ} (hp : DSIC U f p) {x y : T} {r : ℝ}
    (h : Walk U f x y r) : p y - p x ≤ r := by
  induction h with
  | nil => simp
  | @step y r _ z ih => unfold edge; linarith [hp y z]

theorem necessary {p : T → ℝ} (hp : DSIC U f p) : Cyclic U f := by
  intro x r h
  simpa using pathBound hp h

theorem direct (U : T → X → ℝ) (f : T → X) (x y : T) :
    Walk U f x y (edge U f x y) := by
  simpa using (Walk.nil (U := U) (f := f) (x := x)).step y

theorem distanceLe (hc : Cyclic U f) {x y : T} {r : ℝ} (h : Walk U f x y r) :
    dist U f x y ≤ r := by
  apply csInf_le _ (show r ∈ {t | Walk U f x y t} from h)
  refine ⟨-edge U f y x, ?_⟩
  intro t ht
  change Walk U f x y t at ht
  linarith [hc x _ (ht.step x)]

theorem self (hc : Cyclic U f) (x : T) : dist U f x x = 0 := by
  exact le_antisymm (distanceLe hc .nil) (le_csInf ⟨0, Walk.nil⟩ (fun r hr => hc x r hr))

theorem shortest (hc : Cyclic U f) (x : T) : DSIC U f (dist U f x) := by
  intro y z
  have h : dist U f x z - edge U f y z ≤ dist U f x y := by
    refine le_csInf ⟨_, direct U f x y⟩ ?_
    intro r hr
    change Walk U f x y r at hr
    linarith [distanceLe hc (hr.step z)]
  unfold edge at h
  linarith

theorem rochet [Nonempty T] : (∃ p, DSIC U f p) ↔ Cyclic U f := by
  exact ⟨fun ⟨_,h⟩ => necessary h, fun h => ⟨_,shortest h (Classical.arbitrary T)⟩⟩

theorem upper {p : T → ℝ} (hp : DSIC U f p) (x y : T) :
    p y - p x ≤ dist U f x y :=
  le_csInf ⟨_, direct U f x y⟩ (fun _ h => pathBound hp h)

theorem diameter (hc : Cyclic U f) (x y : T) :
    IsGreatest {r | ∃ p q, DSIC U f p ∧ DSIC U f q ∧
      r = (p y - p x) - (q y - q x)} (dist U f x y + dist U f y x) := by
  constructor
  · exact ⟨_,_,shortest hc x, shortest hc y, by rw [self hc, self hc]; ring⟩
  · rintro r ⟨p,q,hp,hq,rfl⟩
    linarith [upper hp x y, upper hq y x]

theorem equivalence [Nonempty T] {q : T → ℝ} (hq : DSIC U f q) :
    (∀ p, DSIC U f p → ∃ k, ∀ y, p y = q y + k) ↔
    ∀ x y, dist U f x y + dist U f y x = 0 := by
  have hc := necessary hq
  constructor
  · intro H x y
    obtain ⟨a, ha⟩ := H _ (shortest hc x)
    obtain ⟨b, hb⟩ := H _ (shortest hc y)
    linarith [ha x, ha y, hb x, hb y, self hc x, self hc y]
  · intro H p hp
    let x := Classical.arbitrary T
    refine ⟨p x - q x, fun y => ?_⟩
    linarith [H x y, upper hp x y, upper hp y x, upper hq x y, upper hq y x]

def Efficient (U : T → X → ℝ) (f : T → X) (O : X → ℝ) :=
  ∀ y z, U y z + O z ≤ U y (f y) + O (f y)

theorem vcg {O : X → ℝ} (h : Efficient U f O) (H : ℝ) :
    DSIC U f (fun y => H - O (f y)) := by
  intro x y
  linarith [h y (f x)]

theorem vcgIR {O : X → ℝ} (h : Efficient U f O) (H : ℝ)
    (outside : ∀ y, ∃ z, H ≤ U y z + O z) : IR U f (fun y => H - O (f y)) := by
  intro y
  obtain ⟨z,hz⟩ := outside y
  linarith [h y z]

theorem grovesUnique [Nonempty T] {O : X → ℝ} (h : Efficient U f O) :
    (∀ p, DSIC U f p → ∃ H, ∀ y, p y = H - O (f y)) ↔
    ∀ x y, dist U f x y + dist U f y x = 0 := by
  rw [← equivalence (vcg h 0)]
  constructor <;> intro H p hp <;> obtain ⟨k,hk⟩ := H p hp <;>
    exact ⟨k, fun y => by linarith [hk y]⟩

theorem singleParameter (q p : ℝ → ℝ) (T : Set ℝ) :
    (∀ x ∈ T, ∀ y ∈ T, y*q x - p x ≤ y*q y - p y) ↔
    ∀ x ∈ T, ∀ y ∈ T, x ≤ y →
      x*(q y-q x) ≤ p y-p x ∧ p y-p x ≤ y*(q y-q x) := by
  constructor
  · intro h x hx y hy _
    constructor <;> linarith [h x hx y hy, h y hy x hx]
  · intro h x hx y hy
    rcases le_total x y with k|k
    · linarith [(h x hx y hy k).2]
    · linarith [(h y hy x hx k).1]
end Menu

namespace Menu
def LocalPrice (t q p : ℕ → ℝ) (i j : ℕ) :=
  t i * (q j-q i) ≤ p j-p i ∧ p j-p i ≤ t j * (q j-q i)

theorem adjacent (t q p : ℕ → ℝ) (N : ℕ)
    (inc : ∀ i j, i < j → j ≤ N → t i < t j) :
    (∀ i j, i ≤ N → j ≤ N → t j*q i-p i ≤ t j*q j-p j) ↔
    ∀ i < N, LocalPrice t q p i (i+1) := by
  constructor
  · intro h i hi
    constructor <;> linarith [h i (i+1) (by omega) hi, h (i+1) i hi (by omega)]
  · intro h
    have mono : ∀ i j, i < j → j ≤ N → LocalPrice t q p i j → q i ≤ q j := by
      intro i j ij jn u
      by_contra! s
      linarith [mul_pos (sub_pos.mpr (inc i j ij jn)) (sub_pos.mpr s), u.1, u.2]
    have full : ∀ i j, i ≤ j → j ≤ N → LocalPrice t q p i j := by
      intro i j le
      induction j, le using Nat.le_induction with
      | base => intro; simp [LocalPrice]
      | succ j ij ih =>
        intro jn
        have u := h j jn
        have w := ih (by omega)
        rcases lt_or_eq_of_le ij with k|k
        · have a := mono i j k (by omega) w
          have b := mono j (j+1) (by omega) jn u
          have d := mul_nonneg (sub_nonneg.mpr (inc i j k (by omega)).le) (sub_nonneg.mpr b)
          have e := mul_nonneg (sub_nonneg.mpr (inc j (j+1) (by omega) jn).le) (sub_nonneg.mpr a)
          constructor <;> linarith [w.1,w.2,u.1,u.2]
        · subst j
          exact u
    intro i j hi hj
    rcases le_total i j with r|r
    · linarith [(full i j r hj).2]
    · linarith [(full j i r hi).1]
end Menu
