import Mathlib
import ZeroToLean.Core

/-!
# Chapter 6: You Are Not a Lottery Ticket

Concepts: luck against skill and the serial-entrepreneur argument; whether one company can
settle the question; the definite/indefinite × optimistic/pessimistic grid and the places and
eras the book assigns to it; process against substance and the "monopoly of one"; indefinite
finance, politics, philosophy and life; whether indefinite optimism can last; evolution against
design; why a plan is undervalued; and what "not a lottery ticket" needs.
-/

namespace ZeroToLean.Ch06

noncomputable section

/-! ## Luck or skill -/

/-- Bezos's joke: half luck, half good timing, the rest brains. -/
theorem bezos_rest : (1 : ℚ) - 1 / 2 - 1 / 2 = 0 := by norm_num

/-- A factor behind an outcome. The chapter's own test for luck is control: earlier
generations did "what you could, not focus on what you couldn't". -/
structure Factor where
  /-- The factor is an ability of the person. -/
  isAbility : Prop
  /-- The factor changes the outcome. -/
  matters : Prop
  /-- The person chose or shaped it. -/
  controlled : Prop

/-- Luck: it matters and the person did not control it. -/
def IsLuck (f : Factor) : Prop := f.matters ∧ ¬f.controlled

/-- Skill: an ability that matters. -/
def IsSkill (f : Factor) : Prop := f.isAbility ∧ f.matters

/-- Ability one is born with: it matters, and nobody chose it. -/
def innateSkill : Factor := ⟨True, True, False⟩

theorem lucky_skill : ∃ f : Factor, IsSkill f ∧ IsLuck f := by
  refine ⟨innateSkill, ?_⟩
  unfold IsSkill IsLuck innateSkill
  exact ⟨⟨trivial, trivial⟩, trivial, id⟩

/-! ## Serial entrepreneurs -/

/-- One founder's two ventures. `p`: chance the first succeeds. `q`: chance the second succeeds
after a first success. `r`: chance it succeeds after a first failure. -/
structure TwoVentures where
  p : ℝ
  q : ℝ
  r : ℝ

/-- Chance that both succeed. -/
def TwoVentures.serial (c : TwoVentures) : ℝ := c.p * c.q

/-- The first result does not change the odds of the second. -/
def TwoVentures.Independent (c : TwoVentures) : Prop := c.q = c.p ∧ c.r = c.p

/-- Luck with cumulative advantage and no skill at all: every founder is the same, the first
venture is a 1-in-10 shot, and a win buys money and contacts that make the next a coin flip. -/
def advantage : TwoVentures := ⟨1 / 10, 1 / 2, 1 / 10⟩

/-- As read: when every founder is the same (success is luck), double wins are no more common
than the chance rate `p²`. -/
def serialOnlyAtChance : Prop :=
  ∀ c : TwoVentures, 0 ≤ c.p → c.p ≤ 1 → 0 ≤ c.q → c.q ≤ 1 → 0 ≤ c.r → c.r ≤ 1 →
    c.serial ≤ c.p ^ 2

theorem serialOnlyAtChance_refuted : ¬serialOnlyAtChance := by
  intro h
  have := h advantage (by norm_num [advantage]) (by norm_num [advantage])
    (by norm_num [advantage]) (by norm_num [advantage]) (by norm_num [advantage])
    (by norm_num [advantage])
  norm_num [advantage, TwoVentures.serial] at this

/-- A share `w` of founders has per-venture odds `pH`, the rest `pL`; ventures are independent
given the founder. -/
def meanRate (w pH pL : ℝ) : ℝ := w * pH + (1 - w) * pL

/-- Chance that a random founder wins twice. -/
def serialRate (w pH pL : ℝ) : ℝ := w * pH ^ 2 + (1 - w) * pL ^ 2

theorem serial_excess (w pH pL : ℝ) :
    serialRate w pH pL - meanRate w pH pL ^ 2 = w * (1 - w) * (pH - pL) ^ 2 := by
  unfold serialRate meanRate; ring

/-- Repaired: with independent ventures, identical founders win twice at exactly `p²`, and
founders who differ win twice more often than the squared mean. Excess repeat success then
shows that founders differ, not why. -/
def serialRevealsDifferences : Prop :=
  (∀ c : TwoVentures, c.Independent → c.serial = c.p ^ 2) ∧
  ∀ w pH pL : ℝ, 0 < w → w < 1 → pH ≠ pL → meanRate w pH pL ^ 2 < serialRate w pH pL

theorem serialRevealsDifferences_holds : serialRevealsDifferences := by
  refine ⟨fun c h => ?_, fun w pH pL hw0 hw1 hne => ?_⟩
  · unfold TwoVentures.serial; rw [h.1]; ring
  · have hne' : pH - pL ≠ 0 := sub_ne_zero.mpr hne
    have hsq : 0 < (pH - pL) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne'))
    have hpos : 0 < w * (1 - w) * (pH - pL) ^ 2 := mul_pos (mul_pos hw0 (by linarith)) hsq
    have := serial_excess w pH pL
    linarith

/-- As read: under independent luck, a double winner among `N` founders is unlikely, whatever
the number of founders. -/
def doubleWinnerUnlikely : Prop :=
  ∀ (p : ℝ) (N : ℕ), 0 ≤ p → p < 1 → 1 - (1 - p ^ 2) ^ N < 1 / 2

set_option maxRecDepth 4000 in
theorem doubleWinnerUnlikely_refuted : ¬doubleWinnerUnlikely := by
  intro h
  have := h (1 / 10) 100 (by norm_num) (by norm_num)
  have h10 : (1 - (1 / 10 : ℝ) ^ 2) ^ 10 ≤ 91 / 100 := by norm_num
  have h100 : (1 - (1 / 10 : ℝ) ^ 2) ^ 100 ≤ (91 / 100) ^ 10 := by
    rw [show (100 : ℕ) = 10 * 10 from rfl, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) h10 10
  have h3 : ((91 : ℝ) / 100) ^ 10 < 1 / 2 := by norm_num
  have h4 := lt_of_le_of_lt h100 h3
  generalize (1 - (1 / 10 : ℝ) ^ 2) ^ 100 = A at this h4
  linarith

/-- Repaired: the claim holds when the expected number of double winners, `N p²`, is below 1/2. -/
def doubleWinnerUnlikelyIfFew : Prop :=
  ∀ (p : ℝ) (N : ℕ), 0 ≤ p → p ≤ 1 → N * p ^ 2 < 1 / 2 → 1 - (1 - p ^ 2) ^ N < 1 / 2

theorem doubleWinnerUnlikelyIfFew_holds : doubleWinnerUnlikelyIfFew := by
  intro p N h0 h1 hN
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hb := one_add_mul_le_pow (a := -p ^ 2) (by linarith) N
  have e1 : (1 + -p ^ 2) = 1 - p ^ 2 := by ring
  have e2 : (N : ℝ) * -p ^ 2 = -(N * p ^ 2) := by ring
  rw [e1, e2] at hb
  linarith

/-! ## One company, one run -/

/-- One run of a company gives an observed success rate of 0 or 1. It misses any true chance
strictly between 0 and 1 by at least the smaller of `p` and `1 - p`. -/
def oneRunMisses : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∀ x : ℝ, (x = 0 ∨ x = 1) → min p (1 - p) ≤ |x - p|

theorem oneRunMisses_holds : oneRunMisses := by
  intro p hp0 hp1 x hx
  rcases hx with rfl | rfl
  · rw [zero_sub, abs_neg, abs_of_pos hp0]; exact min_le_left _ _
  · rw [abs_of_pos (by linarith : (0 : ℝ) < 1 - p)]; exact min_le_right _ _

/-- With 1,000 copies of the world, the observed success rate has variance at most 1/4000,
a standard deviation under 0.016. -/
def thousandRuns : Prop :=
  (∀ p : ℝ, 0 ≤ p → p ≤ 1 → p * (1 - p) / 1000 ≤ 1 / 4000) ∧ (1 / 4000 : ℝ) < (16 / 1000) ^ 2

theorem thousandRuns_holds : thousandRuns := by
  refine ⟨fun p h0 h1 => ?_, by norm_num⟩
  have : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  linarith

/-- Posterior odds for design against chance after one observation with the given likelihoods. -/
def posteriorOdds (prior lDesign lChance : ℝ) : ℝ := prior * (lDesign / lChance)

/-- Three statements in one model: one run cannot pin down a chance; pooled founders separate
identical from differing founders; one detailed plan that comes true can move the odds. -/
def n1Reconciled : Prop :=
  (∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ x : ℝ, (x = 0 ∨ x = 1) → 0 < |x - p|) ∧
  meanRate (1 / 2) 1 0 ^ 2 < serialRate (1 / 2) 1 0 ∧
  posteriorOdds 1 (1 / 2) (1 / 100) = 50

theorem n1Reconciled_holds : n1Reconciled := by
  refine ⟨⟨1 / 2, by norm_num, by norm_num, fun x hx => ?_⟩, by norm_num [meanRate, serialRate],
    by norm_num [posteriorOdds]⟩
  rcases hx with rfl | rfl <;> norm_num

/-! ## Why read this book -/

/-- Expected result when a share `w` of it follows the action `a` and the rest is chance with
mean `m`. -/
def payoff (w m a : ℝ) : ℝ := w * a + (1 - w) * m

theorem advice_value (w m a a' : ℝ) : payoff w m a' - payoff w m a = w * (a' - a) := by
  unfold payoff; ring

/-- Advice is worth nothing when the result is pure chance (a lottery, a slot machine) and is
worth something whenever action has any share at all. -/
def adviceWorth : Prop :=
  (∀ m a a' : ℝ, payoff 0 m a' = payoff 0 m a) ∧
  ∀ w m a a' : ℝ, 0 < w → a < a' → payoff w m a < payoff w m a'

theorem adviceWorth_holds : adviceWorth := by
  refine ⟨fun m a a' => by simp [payoff], fun w m a a' hw ha => ?_⟩
  have h1 := advice_value w m a a'
  have h2 : 0 < w * (a' - a) := mul_pos hw (by linarith)
  linarith

/-- If the result is all chance (`w = 0`), no action changes it. -/
def pureChanceMeansGiveUp : Prop := ∀ m a a' : ℝ, payoff 0 m a = payoff 0 m a'

theorem pureChanceMeansGiveUp_holds : pureChanceMeansGiveUp := fun m a a' => by simp [payoff]

/-! ## Process against substance: spread or focus

`k` pursuits and one unit of effort; exactly one pursuit will turn out to matter. Spreading puts
`1/k` into each. Focusing puts everything into one. A definite person knows which one matters. -/

def spread (f : ℝ → ℝ) (k : ℕ) : ℝ := f (1 / k)
def focusKnown (f : ℝ → ℝ) : ℝ := f 1

def focusWhenKnown : Prop :=
  ∀ f : ℝ → ℝ, Monotone f → ∀ k : ℕ, 1 ≤ k → spread f k ≤ focusKnown f

theorem focusWhenKnown_holds : focusWhenKnown := by
  intro f hf k hk
  unfold spread focusKnown
  apply hf
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [div_le_one hkpos]
  exact_mod_cast hk

/-! ## The four views -/

inductive Determinacy
  | definite
  | indefinite
  deriving DecidableEq, Repr

inductive Outlook
  | optimistic
  | pessimistic
  deriving DecidableEq, Repr

instance : Fintype Determinacy := ⟨{.definite, .indefinite}, fun x => by cases x <;> decide⟩
instance : Fintype Outlook := ⟨{.optimistic, .pessimistic}, fun x => by cases x <;> decide⟩

abbrev View := Determinacy × Outlook

def defOpt : View := (.definite, .optimistic)
def defPess : View := (.definite, .pessimistic)
def indefOpt : View := (.indefinite, .optimistic)
def indefPess : View := (.indefinite, .pessimistic)

def fourViews : Prop :=
  Fintype.card View = 4 ∧
  (∀ v : View, v = defOpt ∨ v = defPess ∨ v = indefOpt ∨ v = indefPess) ∧
  [defOpt, defPess, indefOpt, indefPess].Nodup

theorem fourViews_holds : fourViews := by unfold fourViews; decide

/-- An attitude to the future. -/
structure Attitude where
  /-- Expected change of the future against the present: above 0 better, below 0 worse. -/
  drift : ℝ
  /-- Thinks the future has a knowable shape. -/
  definite : Bool
  /-- Makes specific plans. -/
  plans : Bool

def IsDefOpt (a : Attitude) : Prop := a.definite = true ∧ 0 < a.drift ∧ a.plans = true
def IsDefPess (a : Attitude) : Prop := a.definite = true ∧ a.drift < 0 ∧ a.plans = true
def IsIndefOpt (a : Attitude) : Prop := a.definite = false ∧ 0 < a.drift ∧ a.plans = false
def IsIndefPess (a : Attitude) : Prop := a.definite = false ∧ a.drift < 0 ∧ a.plans = false

/-- In all four definitions, the agent plans exactly when his view is definite. -/
def plansIffDefinite : Prop :=
  ∀ a : Attitude, (IsDefOpt a ∨ IsDefPess a ∨ IsIndefOpt a ∨ IsIndefPess a) →
    a.plans = a.definite

theorem plansIffDefinite_holds : plansIffDefinite := by
  intro a h
  unfold IsDefOpt IsDefPess IsIndefOpt IsIndefPess at h
  rcases h with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩ <;> rw [h1, h3]

theorem optimist_pessimist_exclusive : ∀ a : Attitude, ¬(0 < a.drift ∧ a.drift < 0) :=
  fun _ h => lt_asymm h.1 h.2

/-- As read: the four cells cover every attitude whose planning matches its determinacy. -/
def gridExhaustive : Prop :=
  ∀ a : Attitude, a.plans = a.definite → IsDefOpt a ∨ IsDefPess a ∨ IsIndefOpt a ∨ IsIndefPess a

theorem gridExhaustive_refuted : ¬gridExhaustive := by
  intro h
  rcases h ⟨0, true, true⟩ rfl with h | h | h | h <;>
    simp [IsDefOpt, IsDefPess, IsIndefOpt, IsIndefPess] at h

/-- Repaired: the grid covers every attitude that expects some change. -/
def gridExhaustiveIfChange : Prop :=
  ∀ a : Attitude, a.plans = a.definite → a.drift ≠ 0 →
    IsDefOpt a ∨ IsDefPess a ∨ IsIndefOpt a ∨ IsIndefPess a

theorem gridExhaustiveIfChange_holds : gridExhaustiveIfChange := by
  intro a hp hd
  unfold IsDefOpt IsDefPess IsIndefOpt IsIndefPess
  rcases lt_or_gt_of_ne hd with h | h <;> cases hdef : a.definite <;> rw [hdef] at hp
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, h, hp⟩))
  · exact Or.inr (Or.inl ⟨rfl, h, hp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, h, hp⟩))
  · exact Or.inl ⟨rfl, h, hp⟩

theorem defOpt_exists : ∃ a, IsDefOpt a := ⟨⟨1, true, true⟩, by norm_num [IsDefOpt]⟩
theorem defPess_exists : ∃ a, IsDefPess a := ⟨⟨-1, true, true⟩, by norm_num [IsDefPess]⟩
theorem indefOpt_exists : ∃ a, IsIndefOpt a := ⟨⟨1, false, false⟩, by norm_num [IsIndefOpt]⟩
theorem indefPess_exists : ∃ a, IsIndefPess a := ⟨⟨-1, false, false⟩, by norm_num [IsIndefPess]⟩

/-! ## Eat, drink and be merry -/

/-- Two periods. Income `y1` now and `y2` later; saving `s` now delivers `θ * s` later. -/
def twoPeriod (u : ℝ → ℝ) (y1 y2 θ s : ℝ) : ℝ := u (y1 - s) + u (y2 + θ * s)

/-- As read: facing a worse future, spending everything now is optimal. -/
def spendAllNow : Prop :=
  ∀ u : ℝ → ℝ, Monotone u → ∀ y1 y2 θ s : ℝ, y2 < y1 → 0 ≤ θ → 0 ≤ s → s ≤ y1 →
    twoPeriod u y1 y2 θ s ≤ twoPeriod u y1 y2 θ 0

theorem spendAllNow_refuted : ¬spendAllNow := by
  intro h
  have := h (fun c => min c 1) (fun x y hxy => min_le_min hxy le_rfl) 2 0 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [twoPeriod, min_def] at this

/-- Repaired: if nothing saved survives the decline (`θ = 0`), spending all now is optimal. -/
def spendAllIfSavingsLost : Prop :=
  ∀ u : ℝ → ℝ, Monotone u → ∀ y1 y2 s : ℝ, 0 ≤ s → twoPeriod u y1 y2 0 s ≤ twoPeriod u y1 y2 0 0

theorem spendAllIfSavingsLost_holds : spendAllIfSavingsLost := by
  intro u hu y1 y2 s hs
  unfold twoPeriod
  simp only [zero_mul, add_zero, sub_zero]
  have := hu (by linarith : y1 - s ≤ y1)
  linarith

/-! ## China -/

theorem china_doubling :
    (11 / 10 : ℚ) ^ 7 < 2 ∧ 2 < (11 / 10 : ℚ) ^ 8 ∧
    (34 / 10 : ℚ) < (11 / 10) ^ 13 ∧ (11 / 10 : ℚ) ^ 13 < 35 / 10 := by norm_num

/-- Sustained faster growth closes any gap; a growth edge that lasts 10 years and then fades
never does. `x`: China's income as a share of the rich world's; `g`: its growth factor
relative to theirs. -/
def chinaCatchUp : Prop :=
  (∀ x g : ℝ, 0 < x → 1 < g → ∃ n : ℕ, 1 < x * g ^ n) ∧
  ∃ (x g : ℝ) (T : ℕ), 0 < x ∧ 1 < g ∧ ∀ n : ℕ, x * g ^ (min n T) < 1

theorem china_slowdown (n : ℕ) : (1 / 10 : ℝ) * (11 / 10) ^ (min n 10) < 1 := by
  have h : (11 / 10 : ℝ) ^ (min n 10) ≤ (11 / 10) ^ 10 :=
    pow_le_pow_right₀ (by norm_num) (min_le_right n 10)
  have h2 : (1 / 10 : ℝ) * (11 / 10) ^ 10 < 1 := by norm_num
  have h3 : (1 / 10 : ℝ) * (11 / 10) ^ (min n 10) ≤ (1 / 10) * (11 / 10) ^ 10 :=
    mul_le_mul_of_nonneg_left h (by norm_num)
  linarith

theorem chinaCatchUp_holds : chinaCatchUp := by
  refine ⟨fun x g hx hg => ?_, 1 / 10, 11 / 10, 10, by norm_num, by norm_num, china_slowdown⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / x) hg
  refine ⟨n, ?_⟩
  rw [div_lt_iff₀ hx] at hn
  calc (1 : ℝ) < g ^ n * x := hn
    _ = x * g ^ n := mul_comm _ _

/-! ## Definite optimism: the projects -/

theorem megaprojects :
    (1843 < 1869 ∧ 1869 < 1914 ∧ 1914 < 1929 ∧ 1929 < 1933 ∧ 1933 < 1941 ∧ 1941 < 1956 ∧
      1956 < 1961) ∧
    (1931 - 1929 = 2 ∧ 1937 - 1933 = 4 ∧ 1945 - 1941 = 4 ∧ 1965 - 1956 = 9 ∧ 1972 - 1961 = 11) ∧
    (1929 ≤ 1929 ∧ 1931 ≤ 1939 ∧ 1929 ≤ 1933 ∧ 1937 ≤ 1939) ∧
    ((2222 : ℚ) < 20000 / 9 ∧ (20000 : ℚ) / 9 < 2223) ∧ 6 * 2 = 12 := by norm_num

/-- A country can host the most far-seeing planners while most of its people do not plan. -/
def homeOfPlanners : Prop :=
  ∃ pop : Fin 3 → View, pop 0 = defOpt ∧ (Finset.univ.filter (fun i => pop i = indefOpt)).card = 2

theorem homeOfPlanners_holds : homeOfPlanners :=
  ⟨fun i => if i = 0 then defOpt else indefOpt, by decide⟩

/-! ## The eras the book assigns -/

inductive Place
  | west
  | us
  | europe
  | china
  deriving DecidableEq, Repr

/-- `p.within q`: `p` is part of `q`. -/
def Place.within (p q : Place) : Bool :=
  p == q || (q == .west && (p == .us || p == .europe))

/-- An era the book names: a place, a span of years, and the attitude it assigns. `none` means
the book leaves that axis open. -/
structure Era where
  place : Place
  start : ℕ
  stop : ℕ
  det : Option Determinacy
  out : Option Outlook

def agree {α : Type} [DecidableEq α] : Option α → Option α → Bool
  | some a, some b => decide (a = b)
  | _, _ => true

/-- Two eras clash if they cover the same place in overlapping years and give different
attitudes on some axis. -/
def Era.clash (e f : Era) : Bool :=
  (e.place.within f.place || f.place.within e.place) &&
    (decide (e.start ≤ f.stop) && decide (f.start ≤ e.stop)) &&
    !(agree e.det f.det && agree e.out f.out)

def bookEras : List Era := [
  ⟨.west, 1600, 1969, some .definite, some .optimistic⟩,
  ⟨.us, 1970, 1979, none, some .pessimistic⟩,
  ⟨.us, 1974, 2014, some .indefinite, none⟩,
  ⟨.us, 1982, 2014, some .indefinite, some .optimistic⟩,
  ⟨.europe, 1971, 2014, some .indefinite, some .pessimistic⟩,
  ⟨.china, 2014, 2014, some .definite, some .pessimistic⟩]

def erasOk : Prop := (bookEras.all fun e => bookEras.all fun f => !e.clash f) = true

theorem erasOk_holds : erasOk := by unfold erasOk; decide

def erasConsistent : Prop :=
  erasOk ∧
  Era.clash ⟨.us, 1982, 2014, some .indefinite, some .optimistic⟩
    ⟨.west, 1600, 1990, some .definite, some .optimistic⟩ = true

theorem erasConsistent_holds : erasConsistent := ⟨erasOk_holds, by decide⟩

/-! ## Boomers -/

/-- Years of a childhood (the 18 years from birth year `b`) that fall in the 1970s. -/
def seventiesYears (b : ℕ) : ℕ :=
  ((List.range 18).map (b + ·)).countP fun y => decide (1970 ≤ y ∧ y ≤ 1979)

theorem boomer_childhoods :
    1945 + 18 = 1963 ∧ 1950 + 18 = 1968 ∧ 1955 + 18 = 1973 ∧
    seventiesYears 1945 = 0 ∧ seventiesYears 1950 = 0 ∧ seventiesYears 1955 = 3 := by decide

/-- As read: anyone born in the book's Boomer years (1945–1964) spent less than half of
childhood in the stalled 1970s. -/
def boomerChildhoodBeforeStall : Prop :=
  ∀ b : ℕ, 1945 ≤ b → b ≤ 1964 → 2 * seventiesYears b < 18

theorem boomerChildhoodBeforeStall_refuted : ¬boomerChildhoodBeforeStall := by
  intro h
  have := h 1963 (by norm_num) (by norm_num)
  revert this; decide

/-- Repaired: Gladwell is a Boomer by birth year, 10 of his 18 childhood years fell in the
1970s, and the book's own cohorts (1945–1955) had at most 3. -/
def bookCohortsBeforeStall : Prop :=
  (1945 ≤ 1963 ∧ 1963 ≤ 1964) ∧ seventiesYears 1963 = 10 ∧
  ∀ b : ℕ, 1945 ≤ b → b ≤ 1955 → seventiesYears b ≤ 3

theorem bookCohortsBeforeStall_holds : bookCohortsBeforeStall := by
  refine ⟨by norm_num, by decide, fun b h1 h2 => ?_⟩
  interval_cases b <;> decide

/-- From where person `a` stands, a factor is luck if someone else, or nobody, controls it. -/
def LuckFor {A : Type} (controller : Option A) (a : A) : Prop := controller ≠ some a

/-- Nobody controls it. -/
def Unplanned {A : Type} (controller : Option A) : Prop := controller = none

/-- The step from "luck for me" to "nobody planned it" is invalid. -/
def luckForMeNotUnplanned : Prop :=
  ¬∀ (A : Type) (c : Option A) (a : A), LuckFor c a → Unplanned c

theorem luckForMeNotUnplanned_holds : luckForMeNotUnplanned := by
  intro h
  have := h Bool (some true) false (by simp [LuckFor])
  simp [Unplanned] at this

/-! ## Indefinite finance -/

inductive Job
  | finance
  | law
  | consulting
  | engineering
  deriving DecidableEq, Repr

/-- The chapter's examples: who makes money without a plan to create new wealth. -/
def Job.paysWithoutPlan : Job → Bool
  | .finance => true
  | .law => true
  | .consulting => true
  | .engineering => false

/-- Both statements: finance is the only way, and law is a way. -/
def financeOnlyWay : Prop :=
  (∀ j : Job, Job.paysWithoutPlan j = true → j = .finance) ∧ Job.paysWithoutPlan .law = true

theorem financeOnlyWay_refuted : ¬financeOnlyWay := by
  unfold financeOnlyWay
  rintro ⟨h, hl⟩
  exact absurd (h .law hl) (by decide)

/-- Repaired: finance is one way (the paradigm), and not the only one. -/
def financeParadigm : Prop :=
  Job.paysWithoutPlan .finance = true ∧ ∃ j : Job, j ≠ .finance ∧ Job.paysWithoutPlan j = true

theorem financeParadigm_holds : financeParadigm := by
  unfold financeParadigm
  exact ⟨rfl, .law, by decide, rfl⟩

def mean2 (a b : ℝ) : ℝ := (a + b) / 2
def var2 (a b : ℝ) : ℝ := ((a - b) / 2) ^ 2

/-- Mean-variance score with risk aversion `k`, two equally likely states. -/
def mvScore (k a b : ℝ) : ℝ := mean2 a b - k * var2 a b

/-- For a risk-neutral investor (`k = 0`), taking a position means expecting a gain. -/
def riskNeutralPlaysToWin : Prop :=
  ∀ w1 w2 h1 h2 : ℝ, mvScore 0 w1 w2 < mvScore 0 (w1 + h1) (w2 + h2) → 0 < mean2 h1 h2

theorem riskNeutralPlaysToWin_holds : riskNeutralPlaysToWin := by
  intro w1 w2 h1 h2 h
  simp only [mvScore, mean2, zero_mul, sub_zero] at h ⊢
  linarith

/-- Uncorrelated assets of equal risk: the sum of squared weights (portfolio variance over σ²)
is at least `1/n`, and equal weights reach it. -/
def diversify : Prop :=
  (∀ (n : ℕ) (w : Fin n → ℝ), ∑ i, w i = 1 → 1 / (n : ℝ) ≤ ∑ i, w i ^ 2) ∧
  ∀ n : ℕ, 0 < n → ∑ _i : Fin n, (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ)

theorem diversify_holds : diversify := by
  refine ⟨fun n w hw => ?_, fun n hn => ?_⟩
  · have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := w)
    rw [hw, Finset.card_univ, Fintype.card_fin, one_pow] at h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hw
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ hn']
      linarith [mul_comm (n : ℝ) (∑ i, w i ^ 2)]
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (n : ℝ) * (1 / n) ^ 2 = (n * (1 / n)) * (1 / n) := by ring
      _ = 1 / n := by rw [mul_one_div_cancel hn', one_mul]

/-- The holders in the book's chain. -/
inductive Holder
  | founders
  | bank
  | institutions
  | companies
  deriving DecidableEq, Repr

/-- The book's hand-offs as premises about who passes the money to whom (dividends and buybacks
go to shareholders: the institutions). Then after two hand-offs the money never leaves the loop
between institutions and companies. -/
def chainLoops : Prop :=
  ∀ f : Holder → Holder, f .founders = .bank → f .bank = .institutions →
    f .institutions = .companies → f .companies = .institutions →
    ∀ n : ℕ, f^[n + 2] .founders = .institutions ∨ f^[n + 2] .founders = .companies

theorem chainLoops_holds : chainLoops := by
  intro f h1 h2 h3 h4 n
  induction n with
  | zero => left; show f (f .founders) = .institutions; rw [h1, h2]
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · exact Or.inr h3
    · exact Or.inl h4

/-- On a finite set of holders where everyone passes the money on, its path must repeat. -/
theorem must_cycle {α : Type} [Finite α] (f : α → α) (x : α) :
    ∃ m k : ℕ, 0 < k ∧ f^[k] (f^[m] x) = f^[m] x := by
  obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x)
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · refine ⟨a, b - a, Nat.sub_pos_of_lt hlt, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact h.symm
  · refine ⟨b, a - b, Nat.sub_pos_of_lt hlt, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact h

/-- Choosing after the state is known does at least as well as committing now to any one
project. `p s`: chance of state `s`; `v i s`: payoff of project `i`; `best s`: payoff from
choosing once `s` is known. -/
theorem option_value {S I : Type} [Fintype S] (p : S → ℝ) (v : I → S → ℝ) (best : S → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hbest : ∀ i s, v i s ≤ best s) (i : I) :
    ∑ s, p s * v i s ≤ ∑ s, p s * best s :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hbest i s) (hp s)

def waitingBeatsCommitting : Prop :=
  (∀ (S I : Type) [Fintype S] (p : S → ℝ) (v : I → S → ℝ) (best : S → ℝ),
    (∀ s, 0 ≤ p s) → (∀ i s, v i s ≤ best s) → ∀ i, ∑ s, p s * v i s ≤ ∑ s, p s * best s) ∧
  ∑ s : Fin 2, (1 / 2 : ℝ) * (if s = 0 then 1 else 0) < ∑ _s : Fin 2, (1 / 2 : ℝ) * 1

theorem waitingBeatsCommitting_holds : waitingBeatsCommitting :=
  ⟨fun _ _ _ p v best hp hb i => option_value p v best hp hb i, by norm_num [Fin.sum_univ_two]⟩

/-! ## Indefinite philosophy -/

inductive Method
  | procedural
  | substantive
  deriving DecidableEq, Repr

inductive Ideal
  | patterned
  | historical
  deriving DecidableEq, Repr

/-- A political theory. -/
structure Theory where
  /-- A concrete picture of what the future will look like. -/
  forecast : Bool
  /-- How principles are reached. -/
  method : Method
  /-- What the principles require of the distribution of goods. -/
  ideal : Ideal
  optimistic : Bool

def rawls : Theory := ⟨false, .procedural, .patterned, true⟩
def nozick : Theory := ⟨false, .procedural, .historical, true⟩

def rawlsNozickConsistent : Prop :=
  ∃ r n : Theory, r.forecast = false ∧ n.forecast = false ∧
    r.method = .procedural ∧ n.method = .procedural ∧
    r.ideal = .patterned ∧ n.ideal ≠ .patterned ∧ r.optimistic = true ∧ n.optimistic = true

theorem rawlsNozickConsistent_holds : rawlsNozickConsistent := ⟨rawls, nozick, by decide⟩

/-- Distance between two positions: (how definite, where on distribution against liberty),
with weights on squared differences. -/
def gap (wDet wDist : ℝ) (x y : ℝ × ℝ) : ℝ := wDet * (x.1 - y.1) ^ 2 + wDist * (x.2 - y.2) ^ 2

def rawlsPos : ℝ × ℝ := (0, -1)
def nozickPos : ℝ × ℝ := (0, 1)
def marxPos : ℝ × ℝ := (1, -1)

/-- Rawls is no farther from Nozick than from a definite thinker once determinacy weighs at least
four times as much as distribution. -/
def gapSmallIfDeterminacyWeighs : Prop :=
  ∀ wDet wDist : ℝ, 4 * wDist ≤ wDet →
    gap wDet wDist rawlsPos nozickPos ≤ gap wDet wDist rawlsPos marxPos

theorem gapSmallIfDeterminacyWeighs_holds : gapSmallIfDeterminacyWeighs := by
  intro wDet wDist h
  norm_num [gap, rawlsPos, nozickPos, marxPos]
  linarith

/-! ## Indefinite life -/

def deathInevitableRandom : Prop :=
  ∃ h : ℝ, 0 < h ∧ h < 1 ∧ (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, (1 - h) ^ n < ε) ∧
    ∀ n : ℕ, h * (1 - h) ^ n < 1

theorem deathInevitableRandom_holds : deathInevitableRandom := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun ε hε => exists_pow_lt_of_lt_one hε (by norm_num),
    fun n => ?_⟩
  have h1 : (1 - 1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (1 / 2 : ℝ) * (1 - 1 / 2) ^ n ≤ 1 / 2 * 1 := mul_le_mul_of_nonneg_left h1 (by norm_num)
  linarith

theorem eroom_name : ['e', 'r', 'o', 'o', 'm'].reverse = ['m', 'o', 'o', 'r', 'e'] := by decide

theorem eroom_rate :
    2013 - 1950 = 63 ∧ 63 / 9 = 7 ∧ (1 / 2 : ℚ) ^ 7 = 1 / 128 ∧ 1982 - 1950 = 2014 - 1982 := by
  norm_num

/-! ## Is indefinite optimism even possible? -/

def payOutAndHoard : Prop :=
  ∃ fcf payout retained : ℝ, payout + retained = fcf ∧ 0 < payout ∧ 0 < retained

theorem payOutAndHoard_holds : payOutAndHoard := ⟨2, 1, 1, by norm_num, by norm_num, by norm_num⟩

/-- Chance that the outcome reaches the expectation `e`, for outcomes `x i` with chances `p i`. -/
def metChance {n : ℕ} (p x : Fin n → ℝ) (e : ℝ) : ℝ := ∑ i, if e ≤ x i then p i else 0

def lowBarMet : Prop :=
  ∀ (n : ℕ) (p x : Fin n → ℝ), (∀ i, 0 ≤ p i) → ∀ e e' : ℝ, e ≤ e' →
    metChance p x e' ≤ metChance p x e

theorem lowBarMet_holds : lowBarMet := by
  intro n p x hp e e' h
  unfold metChance
  apply Finset.sum_le_sum
  intro i _
  by_cases h1 : e' ≤ x i
  · have h2 : e ≤ x i := h.trans h1
    simp [h1, h2]
  · by_cases h2 : e ≤ x i
    · simp [h1, h2, hp i]
    · simp [h1, h2]

/-- A society: who plans, and whether the future gets better. -/
structure Society (A : Type) where
  plans : A → Bool
  improves : Prop

/-- Improvement needs at least one planner. -/
def NeedsPlanner {A : Type} (s : Society A) : Prop := s.improves → ∃ a, s.plans a = true

/-- As applied: the conclusion drawn for a society where nobody plans, applied to one where the
attitude only dominates (planners are fewer than half): then the future cannot improve. -/
def majorityIdleBlocksProgress : Prop :=
  ∀ (n : ℕ) (s : Society (Fin n)), NeedsPlanner s →
    2 * (Finset.univ.filter (fun a => s.plans a = true)).card < n → ¬s.improves

theorem majorityIdleBlocksProgress_refuted : ¬majorityIdleBlocksProgress := by
  intro h
  exact h 3 ⟨fun a => decide (a = 0), True⟩ (fun _ => ⟨0, rfl⟩) (by decide) trivial

/-- Repaired: if nobody plans, the future cannot improve. -/
def nobodyPlansBlocksProgress : Prop :=
  ∀ (A : Type) (s : Society A), NeedsPlanner s → (∀ a, s.plans a = false) → ¬s.improves

theorem nobodyPlansBlocksProgress_holds : nobodyPlansBlocksProgress := by
  intro A s h hn hi
  obtain ⟨a, ha⟩ := h hi
  rw [hn a] at ha
  exact Bool.false_ne_true ha

/-- For one company the individual and collective readings coincide. -/
def companyNeedsPlan : Prop :=
  ∀ s : Society Unit, NeedsPlanner s → s.plans () = false → ¬s.improves

theorem companyNeedsPlan_holds : companyNeedsPlan :=
  fun s h hn => nobodyPlansBlocksProgress_holds Unit s h (fun a => by cases a; exact hn)

/-- Variation and selection: each generation keeps the new variant only if it is fitter. -/
def evolve {α : Type} (fit : α → ℝ) (variant : ℕ → α) (x0 : α) : ℕ → α
  | 0 => x0
  | n + 1 =>
    if fit (evolve fit variant x0 n) ≤ fit (variant n) then variant n
    else evolve fit variant x0 n

theorem evolve_mono {α : Type} (fit : α → ℝ) (variant : ℕ → α) (x0 : α) (n : ℕ) :
    fit (evolve fit variant x0 n) ≤ fit (evolve fit variant x0 (n + 1)) := by
  simp only [evolve]
  split_ifs with h
  · exact h
  · exact le_rfl

def selectionProgress : Prop :=
  ∀ (α : Type) (fit : α → ℝ) (variant : ℕ → α) (x0 : α) (n : ℕ),
    fit (evolve fit variant x0 n) ≤ fit (evolve fit variant x0 (n + 1))

theorem selectionProgress_holds : selectionProgress := fun _ fit v x0 n => evolve_mono fit v x0 n

/-- Biology: nobody plans, and selection never lets fitness fall. -/
def biology : Society Unit :=
  ⟨fun _ => false,
    ∀ n : ℕ, evolve id (fun k : ℕ => (k : ℝ)) 0 n ≤ evolve id (fun k : ℕ => (k : ℝ)) 0 (n + 1)⟩

def plannerVsEvolution : Prop :=
  ∃ bio biz : Society Unit, (∀ a, bio.plans a = false) ∧ bio.improves ∧ NeedsPlanner biz

theorem plannerVsEvolution_holds : plannerVsEvolution := by
  refine ⟨biology, ⟨fun _ => true, True⟩, fun _ => rfl, ?_, fun _ => ⟨(), rfl⟩⟩
  intro n
  exact evolve_mono id (fun k : ℕ => (k : ℝ)) 0 n

/-! ## Local and global maxima -/

def IsLocalMaxZ (f : ℤ → ℤ) (x : ℤ) : Prop := f (x + 1) ≤ f x ∧ f (x - 1) ≤ f x
def IsGlobalMaxZ (f : ℤ → ℤ) (x : ℤ) : Prop := ∀ y, f y ≤ f x

/-- Two peaks: a low one at 0 and a high one at 5. -/
def twoPeaks (x : ℤ) : ℤ := if x = 0 then 1 else if x = 5 then 2 else 0

/-- One small step: move to a higher neighbour if there is one, otherwise stay. -/
def climb (f : ℤ → ℤ) (x : ℤ) : ℤ :=
  if f x < f (x + 1) then x + 1 else if f x < f (x - 1) then x - 1 else x

/-- As read: whatever the landscape and the starting point, small steps never reach the global
maximum. -/
def smallStepsNeverGlobal : Prop :=
  ∀ (f : ℤ → ℤ) (x₀ : ℤ) (n : ℕ), ¬IsGlobalMaxZ f ((climb f)^[n] x₀)

/-- A single peak at 0: from 3, three small steps reach it. -/
def onePeak (x : ℤ) : ℤ := -x ^ 2

theorem onePeak_climb : (climb onePeak)^[3] 3 = 0 := by
  have h3 : climb onePeak 3 = 2 := by norm_num [climb, onePeak]
  have h2 : climb onePeak 2 = 1 := by norm_num [climb, onePeak]
  have h1 : climb onePeak 1 = 0 := by norm_num [climb, onePeak]
  show climb onePeak (climb onePeak (climb onePeak 3)) = 0
  rw [h3, h2, h1]

theorem smallStepsNeverGlobal_refuted : ¬smallStepsNeverGlobal := by
  intro h
  apply h onePeak 3 3
  rw [onePeak_climb]
  intro y
  show -y ^ 2 ≤ -(0 : ℤ) ^ 2
  nlinarith [sq_nonneg y]

/-- Repaired: on a rugged landscape small steps can stall for ever below the global maximum. -/
def smallStepsCanStall : Prop :=
  ∃ (f : ℤ → ℤ) (x₀ : ℤ), ∀ n : ℕ, ¬IsGlobalMaxZ f ((climb f)^[n] x₀)

theorem smallStepsCanStall_holds : smallStepsCanStall := by
  have hfix : climb twoPeaks 0 = 0 := by norm_num [climb, twoPeaks]
  refine ⟨twoPeaks, 0, fun n h => ?_⟩
  rw [Function.iterate_fixed hfix n] at h
  have := h 5
  norm_num [twoPeaks] at this

/-- A map a designer believes in, with its peak at 3. -/
def wrongMap (x : ℤ) : ℤ := if x = 3 then 5 else 0

/-- A designer whose map is wrong: the map's global peak lands below the local peak that
iteration reaches on the true landscape. -/
def designNeedsTrueMap : Prop :=
  ∃ (map land : ℤ → ℤ) (xd xl : ℤ), IsGlobalMaxZ map xd ∧ IsLocalMaxZ land xl ∧ land xd < land xl

theorem designNeedsTrueMap_holds : designNeedsTrueMap := by
  refine ⟨wrongMap, twoPeaks, 3, 0, ?_, ?_, ?_⟩
  · intro y
    show (if y = 3 then (5 : ℤ) else 0) ≤ 5
    split_ifs <;> norm_num
  · unfold IsLocalMaxZ twoPeaks; norm_num
  · unfold twoPeaks; norm_num

/-! ## The return of design -/

/-- Founders split by planned or not and succeeded or not, with shares `a` (planned, won),
`b` (planned, lost), `c` (no plan, won), `d` (no plan, lost). As read: if nine in ten winners
planned, planners win more often than non-planners. -/
def planWinnersShowPlanWorks : Prop :=
  ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a + b + c + d = 1 → 0 < a + c →
    9 / 10 ≤ a / (a + c) → c / (c + d) < a / (a + b)

theorem planWinnersShowPlanWorks_refuted : ¬planWinnersShowPlanWorks := by
  intro h
  have := h (9 / 100) (81 / 100) (1 / 100) (9 / 100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- Repaired: planners are over-represented among winners exactly when they win more often. -/
def baseRateDecides : Prop :=
  ∀ a b c d : ℝ, 0 < a + b → 0 < c + d → 0 < a + c → a + b + c + d = 1 →
    (a + b < a / (a + c) ↔ c / (c + d) < a / (a + b))

theorem baseRateDecides_holds : baseRateDecides := by
  intro a b c d hab hcd hac hsum
  rw [lt_div_iff₀ hac, div_lt_div_iff₀ hcd hab]
  have e : a = a * (a + b + c + d) := by rw [hsum, mul_one]
  constructor <;> intro h <;> nlinarith [e]

/-- A takeover bid. -/
structure Bid where
  /-- What the founder thinks the company is worth, given her plans. -/
  founderValue : ℝ
  /-- What the company is worth to the buyer. -/
  bidderValue : ℝ
  offer : ℝ

def Bid.sells (b : Bid) : Prop := b.founderValue ≤ b.offer
def Bid.overpays (b : Bid) : Prop := b.bidderValue < b.offer
def Bid.tooLow (b : Bid) : Prop := b.offer < b.founderValue

/-- As read: every sale overpays and every refusal means the offer was too low. -/
def tooMuchOrTooLittle : Prop := ∀ b : Bid, (b.sells → b.overpays) ∧ (¬b.sells → b.tooLow)

theorem tooMuchOrTooLittle_refuted : ¬tooMuchOrTooLittle := by
  intro h
  have := (h ⟨1, 2, 3 / 2⟩).1 (by norm_num [Bid.sells])
  norm_num [Bid.overpays] at this

/-- Repaired: true when the company is worth less to the buyer than to its founder. -/
def tooMuchOrTooLittleIfNoSynergy : Prop :=
  ∀ b : Bid, b.bidderValue < b.founderValue → (b.sells → b.overpays) ∧ (¬b.sells → b.tooLow)

theorem tooMuchOrTooLittleIfNoSynergy_holds : tooMuchOrTooLittleIfNoSynergy := by
  intro b h
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · unfold Bid.overpays; unfold Bid.sells at hs; linarith
  · unfold Bid.tooLow; unfold Bid.sells at hs; exact lt_of_not_ge hs

/-- A market that sees the future as random gives every business the same chance `qbar`. -/
def planUnderrated : Prop := ∀ qbar q v : ℝ, 0 < v → qbar < q → qbar * v < q * v

theorem planUnderrated_holds : planUnderrated := fun _ _ _ hv h => mul_lt_mul_of_pos_right h hv

/-! ## You are not a lottery ticket -/

/-- A lottery ticket: its odds do not depend on what its holder does. -/
def IsTicket {A : Type} (win : A → ℝ) : Prop := ∀ a b, win a = win b

def ticketWin (b : Bool) : ℝ := if b then 1 / 2 else 1 / 10

theorem ticketWin_not : ¬IsTicket ticketWin := by
  intro h
  have := h true false
  norm_num [ticketWin] at this

theorem ticketWin_bounds : ∀ a, 0 < ticketWin a ∧ ticketWin a < 1 := by
  intro a; cases a <;> norm_num [ticketWin]

def notTicket : Prop := ∃ win : Bool → ℝ, ¬IsTicket win ∧ ∀ a, 0 < win a ∧ win a < 1

theorem notTicket_holds : notTicket := ⟨ticketWin, ticketWin_not, ticketWin_bounds⟩

/-! ## One model for the chapter's premises -/

structure World where
  career : TwoVentures
  business : Society (Fin 3)
  qbar : ℝ
  qPlan : ℝ
  payout : ℝ
  retained : ℝ
  chinaShare : ℝ
  chinaEdge : ℝ
  catchUpYears : ℕ
  bid : Bid
  win : Bool → ℝ

def World.premises (w : World) : Prop :=
  -- a first success raises the odds of a second (the book's concession)
  w.career.r < w.career.q ∧ 0 < w.career.p ∧ w.career.p < 1 ∧
  -- business progress needs a planner; most people do not plan; some do
  NeedsPlanner w.business ∧
  (Finset.univ.filter (fun a => w.business.plans a = true)).card ≤ 1 ∧
  (∃ a, w.business.plans a = true) ∧
  -- the eras the book assigns do not clash
  erasOk ∧
  -- a definite plan really raises the odds above what the market assumes
  w.qbar < w.qPlan ∧
  -- companies pay out some cash and keep the rest
  0 < w.payout ∧ 0 < w.retained ∧
  -- China outgrows the rich world for a while and never catches up
  0 < w.chinaShare ∧ 1 < w.chinaEdge ∧
  (∀ n : ℕ, w.chinaShare * w.chinaEdge ^ (min n w.catchUpYears) < 1) ∧
  -- a founder values her company above the bidder
  w.bid.bidderValue < w.bid.founderValue ∧
  -- odds depend on action, and nothing is certain
  ¬IsTicket w.win ∧ (∀ a, 0 < w.win a ∧ w.win a < 1)

def worldModel : World where
  career := advantage
  business := ⟨fun a => decide (a = 0), True⟩
  qbar := 1 / 10
  qPlan := 1 / 2
  payout := 1
  retained := 1
  chinaShare := 1 / 10
  chinaEdge := 11 / 10
  catchUpYears := 10
  bid := ⟨2, 1, 3 / 2⟩
  win := ticketWin

theorem consistent_holds : ∃ w : World, w.premises := by
  refine ⟨worldModel, ?_⟩
  unfold World.premises
  refine ⟨by norm_num [worldModel, advantage], by norm_num [worldModel, advantage],
    by norm_num [worldModel, advantage], fun _ => ⟨0, rfl⟩, by decide, ⟨0, rfl⟩, erasOk_holds,
    by norm_num [worldModel], by norm_num [worldModel], by norm_num [worldModel],
    by norm_num [worldModel], by norm_num [worldModel], china_slowdown,
    by norm_num [worldModel], ticketWin_not, ticketWin_bounds⟩

/-! ## The ledger -/

open ZeroToLean in
def ledger : List Claim := [
  -- Opening
  { id := "ch06.luck-or-skill", chapter := .ch 6, section_ := "You Are Not a Lottery Ticket",
    text := "The most contested question in business is whether success comes from luck or skill. Gladwell, Buffett, Bezos and Gates all credit luck; perhaps they are being strategically humble.",
    kind := .framework,
    reading := "A framing plus a report of what others said; recorded as assumptions. The chapter later recasts the question as chance against design, about the future rather than the past.",
    prop := True, verdict := .premise },
  { id := "ch06.bezos-shares", chapter := .ch 6, section_ := "You Are Not a Lottery Ticket",
    text := "Bezos jokes that Amazon's success was half luck, half good timing, and the rest brains.",
    kind := .numeric,
    reading := "Shares of one whole: 1 − 1/2 − 1/2.",
    prop := (1 : ℚ) - 1 / 2 - 1 / 2 = 0, verdict := .computed bezos_rest,
    note := "The joke works because the arithmetic leaves nothing for brains." },
  { id := "ch06.gates-lucky-skills", chapter := .ch 6, section_ := "You Are Not a Lottery Ticket",
    text := "Gates says he was lucky to be born with certain skills; the book doubts that this is even possible.",
    kind := .argument,
    reading := "Luck uses the chapter's own test: a factor that matters to the outcome and that the person did not control. Skill: an ability that matters. A model where one factor (inborn ability) is both.",
    prop := ∃ f : Factor, IsSkill f ∧ IsLuck f, verdict := .witnessed lucky_skill,
    note := "Under the chapter's own test, inborn ability is both skill and luck, so Gates's line is coherent; the doubt holds only if luck and skill exclude each other. A charitable reader may take the aside as a puzzle about identity (nobody exists before birth to be lucky), so no flaw is recorded. It matters for the serial-entrepreneur argument: if talent can be luck, evidence that founders differ does not show that success is not luck." },
  { id := "ch06.serial-examples", chapter := .ch 6, section_ := "You Are Not a Lottery Ticket",
    text := "Hundreds of people have started several multimillion-dollar businesses, and a few (Jobs, Dorsey, Musk) several multibillion-dollar ones. In January 2013 Dorsey told his 2 million followers that success is never accidental.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise,
    note := "'Several' is loose: on common counts outside the book, Jobs (Apple, Pixar) and Dorsey (Twitter, Square) have two each." },
  { id := "ch06.success-eases-next", chapter := .ch 6, section_ := "You Are Not a Lottery Ticket",
    text := "Already successful people have an easier time doing new things, through their networks, wealth or experience.",
    kind := .empirical,
    reading := "The book's own concession. Read: the chance of a second success is higher after a first success (q > r in the two-venture model).",
    prop := True, verdict := .premise,
    note := "Used against the serial-entrepreneur argument and in ch06.consistent." },
  { id := "ch06.serial-entrepreneurs", chapter := .ch 6, section_ := "You Are Not a Lottery Ticket",
    text := "Serial entrepreneurship calls the luck explanation into question: if success were mostly luck, serial entrepreneurs probably would not exist.",
    kind := .argument,
    reading := "Pure luck: every founder is the same and outcomes are random. Read the inference as: under pure luck a founder wins twice no more often than the chance rate p². The counter-model is pure luck with cumulative advantage. The repair adds independent ventures.",
    prop := serialOnlyAtChance,
    verdict := .repaired serialRevealsDifferences serialOnlyAtChance_refuted serialRevealsDifferences_holds,
    flaw := some .nonSequitur, minor := true,
    note := "Minor. Repeat winners are expected under pure luck once a first win buys money and contacts, as the book concedes a paragraph later; extra repeat success shows founders differ, not that the difference is skill rather than a lucky starting position. This gap is about what repeat success shows; how many repeat winners chance alone would produce is a separate gap (ch06.serial-base-rate)." },
  { id := "ch06.serial-base-rate", chapter := .ch 6, section_ := "You Are Not a Lottery Ticket",
    text := "If success were mostly luck, serial entrepreneurs 'probably wouldn't exist'.",
    kind := .argument,
    reading := "Independent ventures, N founders, each venture a success with chance p. 'Probably wouldn't exist' read as: the chance that at least one founder wins twice, 1 − (1 − p²)^N, is below 1/2 for every p and N.",
    prop := doubleWinnerUnlikely,
    verdict := .repaired doubleWinnerUnlikelyIfFew doubleWinnerUnlikely_refuted doubleWinnerUnlikelyIfFew_holds,
    flaw := some .nonSequitur,
    note := "A separate gap from ch06.serial-entrepreneurs, which is about cumulative advantage: even with identical founders and independent ventures, whether repeat winners should exist under luck depends on how many founders try and on the base rate, which the book does not give. With 100 founders and a 1-in-10 success rate, a double winner is more likely than not. The claim holds when N·p² < 1/2, plausible for the multibillion tier, not obviously for hundreds of multimillion-dollar repeats." },
  { id := "ch06.sample-size-one", chapter := .ch 6, section_ := "You Are Not a Lottery Ticket",
    text := "The debate cannot be settled objectively: companies are not experiments, each starts once, and statistics does not work with a sample of one.",
    kind := .argument,
    reading := "'Statistics doesn't work' read as estimation: one run's success rate (0 or 1) cannot recover a success chance strictly between 0 and 1; it misses by at least min(p, 1 − p).",
    prop := oneRunMisses, verdict := .proved oneRunMisses_holds,
    note := "True as a point about estimation. A single case can still move a prior-based (Bayesian) judgement, which is not 'objective' in the book's sense; see ch06.n1-reconciled." },
  { id := "ch06.thousand-copies", chapter := .ch 6, section_ := "You Are Not a Lottery Ticket",
    text := "A scientific answer about Facebook would need 1,000 copies of the world, with Facebook started in each.",
    kind := .numeric,
    reading := "With 1,000 independent runs the observed success rate has variance p(1 − p)/1000 ≤ 1/4000, a standard deviation under 1.6 percentage points.",
    prop := thousandRuns, verdict := .computed thousandRuns_holds },
  { id := "ch06.n1-reconciled", chapter := .ch 6, section_ := "You Are Not a Lottery Ticket",
    text := "The book says one company's history cannot settle luck against skill, yet it argues from serial entrepreneurs and later from the plans of Apple and Facebook.",
    kind := .argument,
    reading := "Three statements in one model: (1) one run cannot pin down a success chance; (2) pooled founders separate identical from differing founders (double-win rate above the squared mean); (3) a detailed plan that comes true, which chance would match 1 time in 100 and design half the time (our illustrative odds), multiplies the odds for design by 50.",
    prop := n1Reconciled, verdict := .witnessed n1Reconciled_holds,
    note := "No contradiction under a fair reading: the sample-of-one point concerns outcomes alone, serial data pool many founders, and a plan that comes true is a different kind of evidence. The serial argument still treats different companies as comparable trials, which sits uneasily with 'every company starts in unique circumstances'." },
  { id := "ch06.luck-mastered", chapter := .ch 6, section_ := "You Are Not a Lottery Ticket",
    text := "From the Renaissance to the mid-20th century luck was something to master; Emerson and Amundsen (writing in 1912 after reaching the South Pole) held that strong people make their own luck.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise,
    note := "Outside the book: Amundsen reached the Pole in December 1911 and published in 1912, so the dates agree." },
  { id := "ch06.why-read", chapter := .ch 6, section_ := "You Are Not a Lottery Ticket",
    text := "If your life is mainly chance, why read this book? Stories of lottery winners teach nothing, as a slot-machine guide cannot tell you how to win.",
    kind := .argument,
    reading := "Expected result = w·action + (1 − w)·mean of chance. Advice changes the action. Claim: advice is worth nothing when w = 0 (a lottery or slot machine) and something whenever w > 0.",
    prop := adviceWorth, verdict := .proved adviceWorth_holds,
    note := "Valid for pure chance. 'Mainly chance' (0 < w < 1/2) still leaves advice some value, scaled by w; the rhetorical question overstates a little, but the lottery sentence is exact." },
  { id := "ch06.chance-or-design", chapter := .ch 6, section_ := "You Are Not a Lottery Ticket",
    text := "Debates about past luck matter less than the question about the future: is it a matter of chance or design?",
    kind := .normative, reading := "Recorded as the chapter's guiding question.",
    prop := True, verdict := .premise },
  -- Can You Control Your Future?
  { id := "ch06.definite-indefinite", chapter := .ch 6, section_ := "Can You Control Your Future?",
    text := "You can expect the future to take a definite form or treat it as hazily uncertain. A definite view makes it sensible to plan and shape the future; an indefinite one leads people to give up on mastering it.",
    kind := .definition,
    reading := "Recorded as an assumption: it defines the determinacy axis. Modelled as an attitude with an expected drift (better or worse), a definite flag and a plans flag; the book's four definitions tie planning to determinacy by construction (plansIffDefinite), so Lean has nothing to check.",
    prop := True, verdict := .premise,
    note := "The grid ties knowing the future's shape to planning by definition. A fatalist who expects a definite future but sees nothing to do has no cell." },
  { id := "ch06.random-gives-up", chapter := .ch 6, section_ := "Can You Control Your Future?",
    text := "If you expect an indefinite future ruled by randomness, you will give up trying to master it.",
    kind := .argument,
    reading := "Read as describing people who believe outcomes are beyond their influence: 'ruled by randomness' means the result does not depend on action at all (w = 0 in the expected result w·action + (1 − w)·chance). Given that belief, no action changes the expected result, so effort spent on mastery buys nothing.",
    prop := pureChanceMeansGiveUp,
    verdict := .proved pureChanceMeansGiveUp_holds,
    note := "Describes how people behave when they think outcomes are beyond their influence; given that belief, giving up on mastery follows. The résumé builders and diversifiers fit, since they hedge instead of trying to master." },
  { id := "ch06.process-trumps-substance", chapter := .ch 6, section_ := "Can You Control Your Future?",
    text := "Indefinite attitudes explain what is most dysfunctional today: process trumps substance, students hoard extracurriculars and a diverse résumé for an unknowable future, and nobody gets into Stanford by excelling at one thing unless it involves a ball.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch06.focus-when-known", chapter := .ch 6, section_ := "Can You Control Your Future?",
    text := "A definite person determines the one best thing to do and then does it.",
    kind := .argument,
    reading := "k pursuits, one unit of effort, exactly one pursuit matters. If you know which one and the payoff rises with effort, putting all effort there beats spreading 1/k to each.",
    prop := focusWhenKnown, verdict := .proved focusWhenKnown_holds },
  { id := "ch06.monopoly-of-one", chapter := .ch 6, section_ := "Can You Control Your Future?",
    text := "Instead of many-sided mediocrity called well-roundedness, be great at something substantive: a monopoly of one.",
    kind := .argument,
    reading := "Read, as the passage says, of someone who has already determined the one best thing: k pursuits, one unit of effort, exactly one pursuit matters and she knows which. For any payoff that rises with effort, putting it all there (f(1)) beats spreading 1/k to each (f(1/k)).",
    prop := focusWhenKnown,
    verdict := .proved focusWhenKnown_holds,
    note := "The passage is about someone who has already worked out the one best thing, and then focus beats spreading for any increasing payoff. Whether focus pays without that knowledge needs increasing returns, which the book does not argue here." },
  { id := "ch06.optimist-pessimist", chapter := .ch 6, section_ := "Can You Control Your Future?",
    text := "You can expect the future to be better or worse than the present: optimists welcome it, pessimists fear it.",
    kind := .definition,
    reading := "Optimist: expected drift above 0; pessimist: below 0. The two exclude each other.",
    prop := ∀ a : Attitude, ¬(0 < a.drift ∧ a.drift < 0), verdict := .proved optimist_pessimist_exclusive },
  { id := "ch06.four-views", chapter := .ch 6, section_ := "Can You Control Your Future?",
    text := "Combining definite or indefinite with optimistic or pessimistic yields four views.",
    kind := .framework,
    reading := "View = determinacy × outlook. The book's count, recomputed: there are exactly 2 × 2 = 4 views, each is one of the four named ones, and the four are distinct.",
    prop := fourViews, verdict := .computed fourViews_holds },
  { id := "ch06.four-views-exhaustive", chapter := .ch 6, section_ := "Can You Control Your Future?",
    text := "The future can be expected to be either better or worse, so the four views cover the options.",
    kind := .framework,
    reading := "Attitudes whose planning matches their determinacy, as in the book's definitions. As read: every such attitude falls in one of the four cells.",
    prop := gridExhaustive,
    verdict := .repaired gridExhaustiveIfChange gridExhaustive_refuted gridExhaustiveIfChange_holds,
    flaw := some .falseDilemma, minor := true,
    note := "Minor. Expecting no change (drift 0: stasis, or cyclical time) fits no cell. With a nonzero drift the grid is exhaustive. The book could fold stasis into pessimism, as its remarks on myths of decline suggest, but does not say so." },
  -- Indefinite Pessimism
  { id := "ch06.indef-pess-def", chapter := .ch 6, section_ := "Indefinite Pessimism",
    text := "An indefinite pessimist sees a bleak future but has no idea what to do about it.",
    kind := .definition, reading := "Indefinite, expected drift below 0, no plans. The definition is satisfiable.",
    prop := ∃ a, IsIndefPess a, verdict := .witnessed indefPess_exists },
  { id := "ch06.europe", chapter := .ch 6, section_ := "Indefinite Pessimism",
    text := "Every culture has a myth of decline and almost all peoples have been pessimists. Europe has been indefinitely pessimistic since the early 1970s: the Eurozone is in slow crisis and its central bank only improvises.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch06.eat-drink-merry", chapter := .ch 6, section_ := "Indefinite Pessimism",
    text := "The indefinite pessimist can only wait for the decline, so he might as well eat, drink and be merry; hence Europe's vacation mania.",
    kind := .argument,
    reading := "Two periods, increasing utility u; income y1 now, y2 < y1 later (the decline); saving s now yields θ·s later. As read: with any increasing u and a worse future, spending everything now is optimal.",
    prop := spendAllNow,
    verdict := .repaired spendAllIfSavingsLost spendAllNow_refuted spendAllIfSavingsLost_holds,
    flaw := some .nonSequitur, minor := true,
    note := "Minor. A worse future is usually a reason to save, and saving needs no definite plan; spending everything follows only if savings will not survive the decline, which 'catastrophic' only hints at." },
  -- Definite Pessimism
  { id := "ch06.def-pess-def", chapter := .ch 6, section_ := "Definite Pessimism",
    text := "A definite pessimist believes the future can be known and will be bleak, so he prepares for it.",
    kind := .definition, reading := "Definite, expected drift below 0, plans. The definition is satisfiable.",
    prop := ∃ a, IsDefPess a, verdict := .witnessed defPess_exists },
  { id := "ch06.china", chapter := .ch 6, section_ := "Definite Pessimism",
    text := "China is the most definitely pessimistic place today: it grows by copying what worked in the West, burning coal to build factories; its leaders remember famine; the rich move money abroad and the poor save all they can; it fears it will not take over the world.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise,
    note := "Copying what already works is 1 → n progress in the book's terms." },
  { id := "ch06.china-growth", chapter := .ch 6, section_ := "Definite Pessimism",
    text := "China's economy has grown about 10% a year since 2000.",
    kind := .numeric,
    reading := "At 10% a year output doubles every 7 to 8 years (1.1^7 < 2 < 1.1^8) and grows about 3.45-fold from 2000 to 2013.",
    prop := (11 / 10 : ℚ) ^ 7 < 2 ∧ 2 < (11 / 10 : ℚ) ^ 8 ∧
      (34 / 10 : ℚ) < (11 / 10) ^ 13 ∧ (11 / 10 : ℚ) ^ 13 < 35 / 10,
    verdict := .computed china_doubling },
  { id := "ch06.china-never-catch-up", chapter := .ch 6, section_ := "Definite Pessimism",
    text := "China grows fast only because its base is low; with resource prices rising, its living standards can never catch up with the richest countries'.",
    kind := .argument,
    reading := "x: China's income as a share of the rich world's; g: its growth factor relative to theirs. Two parts: sustained faster growth closes any gap; a path that grows faster for 10 years and then matches the rich world never closes it.",
    prop := chinaCatchUp, verdict := .proved chinaCatchUp_holds,
    note := "'Never' and 10% growth fit together only if the growth edge fades, which the low-base remark supplies. Kept up indefinitely, any edge closes any gap in finite time." },
  -- Definite Optimism
  { id := "ch06.def-opt-def", chapter := .ch 6, section_ := "Definite Optimism",
    text := "To a definite optimist, the future will be better if he plans and works to make it better.",
    kind := .definition, reading := "Definite, expected drift above 0, plans. The definition is satisfiable.",
    prop := ∃ a, IsDefOpt a, verdict := .witnessed defOpt_exists },
  { id := "ch06.west-definite", chapter := .ch 6, section_ := "Definite Optimism",
    text := "From the 17th century to the 1950s and 1960s definite optimists led the West; Marx and Engels praised the colossal productive forces of the 19th-century business class.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch06.megaprojects", chapter := .ch 6, section_ := "Definite Optimism",
    text := "Thames Tunnel 1843, Suez 1869, Panama 1914; the Empire State Building (1929–31) and Golden Gate Bridge (1933–37) during the Depression; the Manhattan Project 1941–45; Interstates from 1956 with 20,000 miles open by 1965; Apollo 1961–72 with 12 men on the moon.",
    kind := .numeric,
    reading := "Dates in order; durations 2, 4, 4, 9 and 11 years; both Depression projects began and ended inside 1929–1939; 20,000 miles over 9 years is about 2,222 miles a year; six landings with two moonwalkers each make 12.",
    prop := (1843 < 1869 ∧ 1869 < 1914 ∧ 1914 < 1929 ∧ 1929 < 1933 ∧ 1933 < 1941 ∧ 1941 < 1956 ∧
        1956 < 1961) ∧
      (1931 - 1929 = 2 ∧ 1937 - 1933 = 4 ∧ 1945 - 1941 = 4 ∧ 1965 - 1956 = 9 ∧ 1972 - 1961 = 11) ∧
      (1929 ≤ 1929 ∧ 1931 ≤ 1939 ∧ 1929 ≤ 1933 ∧ 1937 ≤ 1939) ∧
      ((2222 : ℚ) < 20000 / 9 ∧ (20000 : ℚ) / 9 < 2223) ∧ 6 * 2 = 12,
    verdict := .computed megaprojects,
    note := "The count of six landings (Apollo 11, 12, 14, 15, 16, 17) is outside knowledge; the other checks use only the book's dates." },
  { id := "ch06.us-home-definite", chapter := .ch 6, section_ := "Definite Optimism",
    text := "The United States has always been home to the most far-seeing definite optimists, yet indefinite optimism has dominated American thinking since 1982.",
    kind := .argument,
    reading := "'Home to the most far-seeing' concerns a few people; 'dominated' concerns the majority. Model: three people, one definite optimist and two indefinite optimists.",
    prop := homeOfPlanners, verdict := .witnessed homeOfPlanners_holds,
    note := "No contradiction: a country can host the best planners while most of its people do not plan. The book's own Jobs and Zuckerberg fit this picture." },
  { id := "ch06.reber-plan", chapter := .ch 6, section_ := "Definite Optimism",
    text := "In the late 1940s schoolteacher John Reber proposed dams across San Francisco Bay and 20,000 acres of new land; Congress held hearings and the Army Corps built a 1.5-acre model whose tests showed flaws. Today such a plan would be called crankery or hubris; in the 1950s big plans were thought too important to leave to experts.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise,
    note := "No clash with 'too important to be left to experts': an amateur proposed and the experts tested. The chapter's showcase of a bold plan is one that failed when tested." },
  -- Indefinite Optimism
  { id := "ch06.indef-opt-def", chapter := .ch 6, section_ := "Indefinite Optimism",
    text := "To an indefinite optimist the future will be better, but he does not know how, so he makes no specific plans and sees no reason to design it.",
    kind := .definition, reading := "Indefinite, expected drift above 0, no plans. The definition is satisfiable.",
    prop := ∃ a, IsIndefOpt a, verdict := .witnessed indefOpt_exists },
  { id := "ch06.us-since-1982", chapter := .ch 6, section_ := "Indefinite Optimism",
    text := "After a brief pessimistic phase in the 1970s, indefinite optimism has dominated America since the 1982 bull market. Bankers, lawyers, private-equity investors and consultants rearrange what exists rather than build, and they attract Ivy League optionality chasers.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch06.era-timeline", chapter := .ch 6, section_ := "Indefinite Optimism",
    text := "The eras the book assigns: the West definitely optimistic to the 1960s; America pessimistic in the 1970s and indefinitely optimistic since 1982, its government indefinite for 40 years; Europe indefinitely pessimistic since the early 1970s; China definitely pessimistic today.",
    kind := .framework,
    reading := "Each era is a place, a span of years and an attitude, with an axis left open where the book leaves it open (America's 1970s phase has no stated determinacy). Two eras clash if one place contains the other, the years overlap and the attitudes differ. The book's eras, so encoded, form a model with no clash; the test does catch a real clash (America definite and indefinite in 1990).",
    prop := erasConsistent, verdict := .witnessed erasConsistent_holds,
    note := "Consistent, but only because the book leaves the determinacy of America's 1970s open; the government's indefinite creep from about 1974 makes it indefinite. Outside the book: Rawls (1971) and Nozick (1974) published their main works in that pessimistic decade, yet the book counts them optimists; individuals can differ from the national mood." },
  { id := "ch06.boomer-childhood", chapter := .ch 6, section_ := "Indefinite Optimism",
    text := "Whether born in 1945, 1950 or 1955, a Boomer saw things get better every year for 18 years; technological progress then stalled in the 1970s.",
    kind := .numeric,
    reading := "18-year childhoods end in 1963, 1968 and 1973; the years of each that fall in the 1970s number 0, 0 and 3.",
    prop := 1945 + 18 = 1963 ∧ 1950 + 18 = 1968 ∧ 1955 + 18 = 1973 ∧
      seventiesYears 1945 = 0 ∧ seventiesYears 1950 = 0 ∧ seventiesYears 1955 = 3,
    verdict := .computed boomer_childhoods,
    note := "Consistent if the stall began around 1973. 'Better every year' is loose: outside the book, US output per head fell in some recession years, such as 1949 and 1958." },
  { id := "ch06.boomers-entitled", chapter := .ch 6, section_ := "Indefinite Optimism",
    text := "Boomers grew used to effortless progress; when it stalled, rising inequality kept life improving for the elite, who assume tracked careers will work for their children too.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch06.boomers-misread-luck", chapter := .ch 6, section_ := "Indefinite Optimism",
    text := "Progress came to the Boomers through no effort of their own, so a generation learned to overrate chance and underrate planning.",
    kind := .argument,
    reading := "A factor is luck for person a if a does not control it; it is unplanned if nobody controls it. The book's diagnosis: the step from 'luck for me' to 'unplanned' is invalid.",
    prop := luckForMeNotUnplanned, verdict := .proved luckForMeNotUnplanned_holds,
    note := "Sound: progress planned by an earlier generation is luck from the child's seat but not chance. It is the same one-agent-versus-everyone gap that the book's own unsustainability argument falls into (ch06.unsustainable)." },
  { id := "ch06.gladwell-gates", chapter := .ch 6, section_ := "Indefinite Optimism",
    text := "Gladwell explains Gates's success by a fortunate context: a good family, a private school with a computer lab, Paul Allen as a friend. His seemingly contrarian account is the conventional view of his generation.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch06.gladwell-boomer", chapter := .ch 6, section_ := "Indefinite Optimism",
    text := "To understand Gladwell you must understand his historical context as a Boomer, born in 1963.",
    kind := .argument,
    reading := "The book's mechanism for Boomer optimism is a childhood of automatic progress before the 1970s stall. As read: anyone born in the book's Boomer years (1945–1964) spent less than half of childhood in the 1970s.",
    prop := boomerChildhoodBeforeStall,
    verdict := .repaired bookCohortsBeforeStall boomerChildhoodBeforeStall_refuted bookCohortsBeforeStall_holds,
    flaw := some .equivocation,
    note := "'Boomer' is used as a birth bracket, which fits Gladwell, and as a childhood of effortless progress, which does not: 10 of his first 18 years fell in the 1970s, the decade the book calls pessimistic and stalled. The book's own cohorts (1945–1955) had at most 3 such years. The argument needs a second channel, such as culture passed down from older Boomers." },
  -- Our Indefinitely Optimistic World
  { id := "ch06.our-world", chapter := .ch 6, section_ := "Our Indefinitely Optimistic World",
    text := "Today's world is indefinitely optimistic across finance, politics, philosophy and the approach to life and biology.",
    kind := .framework, reading := "A heading claim; the four sections below give the cases.",
    prop := True, verdict := .premise },
  -- Indefinite Finance
  { id := "ch06.finance-only-way", chapter := .ch 6, section_ := "Indefinite Finance",
    text := "Finance epitomizes indefinite thinking because it is the only way to make money when you have no idea how to create wealth.",
    kind := .argument,
    reading := "'Only way' taken literally, together with the book's own statements that lawyers and consultants also make money from what already exists, and that graduates without a plan go to law school or Wall Street.",
    prop := financeOnlyWay,
    verdict := .repaired financeParadigm financeOnlyWay_refuted financeParadigm_holds,
    flaw := some .contradiction, minor := true,
    note := "Minor. Literally, 'only' clashes with the law and consulting examples in the adjacent sentences. Read as 'the paradigm case' (finance is one such way, alongside law and consulting), the passage is consistent." },
  { id := "ch06.wall-street", chapter := .ch 6, section_ := "Indefinite Finance",
    text := "Bright graduates go to Wall Street because they have no plan; inside finance the market is held to be random and nothing specific can be known.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch06.wouldnt-play-to-lose", chapter := .ch 6, section_ := "Indefinite Finance",
    text := "Finance is still optimistic: you would not play in the markets if you expected to lose.",
    kind := .argument,
    reading := "Read of people who go into finance to make money, for whom playing means expecting a gain: a risk-neutral investor (mean-variance score with risk aversion k = 0), two equally likely states. A position that raises his score has a positive expected return.",
    prop := riskNeutralPlaysToWin,
    verdict := .proved riskNeutralPlaysToWin_holds,
    note := "Said of people who go into finance to make money, for whom playing means expecting a gain; read that way it holds. Hedgers accept expected losses, but the passage is not about them." },
  { id := "ch06.diversification", chapter := .ch 6, section_ := "Indefinite Finance",
    text := "Because the market is held to be random, diversification becomes supremely important.",
    kind := .argument,
    reading := "n assets with equal, uncorrelated risk: portfolio variance is proportional to the sum of squared weights. That sum is at least 1/n for any weights adding to 1, and equal weights reach it.",
    prop := diversify, verdict := .proved diversify_holds,
    note := "Given the premise that nothing specific can be known, spreading is the right response. The book's complaint is with the premise, not the logic." },
  { id := "ch06.money-chain", chapter := .ch 6, section_ := "Indefinite Finance",
    text := "When founders sell, they give the money to a bank, the bank to institutional investors, they buy stocks, companies pay dividends or buy back shares, and the cycle repeats.",
    kind := .argument,
    reading := "The book's hand-offs as premises: founders to bank, bank to institutions, institutions to companies (buying stock), and companies back to the institutions (dividends and buybacks go to shareholders, read as the institutions). Conclusion: from the second hand-off on, the money is always with the institutions or the companies.",
    prop := chainLoops, verdict := .proved chainLoops_holds,
    note := "After two hand-offs the money enters a two-step loop between institutions and companies and never leaves it; founders and bank are passed once." },
  { id := "ch06.money-must-cycle", chapter := .ch 6, section_ := "Indefinite Finance",
    text := "At no point does anyone in the chain know what to do with the money in the real economy.",
    kind := .argument,
    reading := "Holders form a finite set and each passes the money to another holder; nobody keeps it for a project. Then the money's path must repeat: some holder it reaches gets it back after k ≥ 1 hand-offs.",
    prop := ∀ (α : Type) [Finite α] (f : α → α) (x : α), ∃ m k : ℕ, 0 < k ∧ f^[k] (f^[m] x) = f^[m] x,
    verdict := .proved fun _ _ f x => must_cycle f x,
    note := "The cycle is forced by finiteness once nobody keeps the money for a project, so the model fits 'passing money along'. It leaves out the companies' real operations, which produce the free cash flow; read charitably, nobody knows what to do with the surplus." },
  { id := "ch06.money-option-value", chapter := .ch 6, section_ := "Indefinite Finance",
    text := "In an indefinite world people prefer unlimited optionality: money is worth more than anything you could do with it. Only in a definite future is money a means to an end.",
    kind := .argument,
    reading := "Before the uncertainty resolves: choosing a project after the state of the world is known does at least as well as committing now to any one project, and sometimes strictly better.",
    prop := waitingBeatsCommitting, verdict := .proved waitingBeatsCommitting_holds,
    note := "Holds before the uncertainty resolves. If the holder never commits, the option is never used and yields nothing, which is the book's complaint. With one known state (a definite future) waiting adds nothing, matching 'a means to an end'." },
  -- Indefinite Politics
  { id := "ch06.politics", chapter := .ch 6, section_ := "Indefinite Politics",
    text := "Politicians track polls at every moment, and Nate Silver's short-range forecasts fascinate more than visions of the next decades. Government, once able to build the bomb and reach the moon, now mainly provides insurance and sends checks; raising discretionary spending would need definite plans.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch06.entitlements-1975", chapter := .ch 6, section_ := "Indefinite Politics",
    text := "After 40 years of indefinite creep, entitlement spending has exceeded discretionary spending every year since 1975.",
    kind := .numeric,
    reading := "Taking 2014, the year of publication, as today: 40 years back is 1974, and 1975 is 39 years back.",
    prop := 2014 - 40 = 1974 ∧ 2014 - 1975 = 39, verdict := .computed (by decide),
    note := "The two dates agree within the book's rounding. The ratio of the two kinds of spending also grows with an older population and health costs, so 'no surprise' shows fit with indefiniteness, not proof of it." },
  -- Indefinite Philosophy
  { id := "ch06.philosophy-eras", chapter := .ch 6, section_ := "Indefinite Philosophy",
    text := "Ancient philosophers (Plato, Aristotle, Epicurus, Lucretius) were pessimists; 19th-century thinkers from Spencer through Hegel to Marx were definite optimists; Rawls and Nozick, the leading late-20th-century thinkers, were indefinite optimists with no specific vision of the future.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch06.rawls-nozick", chapter := .ch 6, section_ := "Indefinite Philosophy",
    text := "Rawls imagined a stable, fair society; Nozick opposed Rawls's 'patterned' justice and allowed any voluntary exchange; both focused on process and had no specific vision of the future.",
    kind := .argument,
    reading := "A theory has a forecast flag (a concrete picture of the future), a method (procedural or not), an ideal (patterned or historical) and an outlook. A model with both: Rawls with no forecast, procedural, patterned, optimistic; Nozick with no forecast, procedural, historical, optimistic.",
    prop := rawlsNozickConsistent, verdict := .witnessed rawlsNozickConsistent_holds,
    note := "The descriptions look inconsistent (a patterned ideal and a vision of a stable society against 'process' and 'no vision') but fit together: Rawls's method is a procedure while its result is a pattern, and a normative ideal is not a forecast of the future." },
  { id := "ch06.veil", chapter := .ch 6, section_ := "Indefinite Philosophy",
    text := "Rawls's veil of ignorance makes fair reasoning impossible for anyone who knows the world as it concretely is; arguing over process has become a way to defer concrete plans.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise,
    note := "Outside the book: the paraphrase is stronger than Rawls; behind the veil the parties know general facts about society and lack only knowledge of their own place in it." },
  { id := "ch06.differences-exaggerated", chapter := .ch 6, section_ := "Indefinite Philosophy",
    text := "We exaggerate the differences between left-liberal egalitarianism and libertarian individualism because almost everyone shares their indefinite attitude.",
    kind := .argument,
    reading := "Positions as (how definite, where on distribution against liberty), coordinates ours: Rawls (0, −1), Nozick (0, 1), Marx (1, −1). Distance is a weighted sum of squared differences. Once determinacy weighs at least four times as much as distribution, the chapter's thesis that determinacy matters more, Rawls is no farther from Nozick than from a definite thinker.",
    prop := gapSmallIfDeterminacyWeighs,
    verdict := .proved gapSmallIfDeterminacyWeighs_holds,
    note := "It follows once determinacy counts for more than views on distribution, which is the chapter's thesis. It depends on that thesis and adds no separate support for it." },
  -- Indefinite Life
  { id := "ch06.defeat-death", chapter := .ch 6, section_ := "Indefinite Life",
    text := "Our ancestors sought to extend life: the 16th-century search for a Fountain of Youth, Bacon's call for life-prolonging medicine, Boyle's 1660s wish list; Bacon died in 1626 after freezing a chicken.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch06.life-tables", chapter := .ch 6, section_ := "Indefinite Life",
    text := "19th-century insurers and statisticians reduced death to a probability; life tables made the current lifespan seem natural, and we gave up searching for secrets of longevity.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise,
    note := "Outside the book: life tables go back to Graunt (1662) and Halley (1693), the decade of Boyle's wish list; read charitably as the 19th-century rise of actuarial science, such as Gompertz's law of mortality (1825)." },
  { id := "ch06.death-inevitable-random", chapter := .ch 6, section_ := "Indefinite Life",
    text := "Our society holds that death is both inevitable and random.",
    kind := .argument,
    reading := "A model with a constant yearly death chance h with 0 < h < 1 (h = 1/2 in the witness): the chance of surviving n years falls below any ε (inevitable), while no single year carries death for certain (random).",
    prop := deathInevitableRandom, verdict := .witnessed deathInevitableRandom_holds,
    note := "The twin ideas are consistent." },
  { id := "ch06.biotech", chapter := .ch 6, section_ := "Indefinite Life",
    text := "Since Fleming found penicillin by accident in 1928, drug discovery screens compounds at random. Biotech tries what might work instead of refining theories, its professors consult part-time, and biologists blame the hardness of biology; regulation holds biotech back, indefinite optimism more so.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise,
    note := "The chart comparing biotech and software startups is not in the text available here." },
  { id := "ch06.eroom-name", chapter := .ch 6, section_ := "Indefinite Life",
    text := "Eroom's law is Moore's law backward.",
    kind := .numeric, reading := "The name: 'eroom' reversed is 'moore'.",
    prop := ['e', 'r', 'o', 'o', 'm'].reverse = ['m', 'o', 'o', 'r', 'e'], verdict := .computed eroom_name,
    note := "Backward in name and direction only: Moore's law doubles roughly every two years, Eroom's halves every nine." },
  { id := "ch06.eroom-rate", chapter := .ch 6, section_ := "Indefinite Life",
    text := "The number of new drugs approved per billion dollars of R&D has halved every nine years since 1950.",
    kind := .numeric,
    reading := "From 1950 to 2013 is 63 years, seven halvings: a 128-fold fall. The spans 1950–1982 and 1982–2014 are equal, so the stated constant rate gives the same fall before and after 1982.",
    prop := 2013 - 1950 = 63 ∧ 63 / 9 = 7 ∧ (1 / 2 : ℚ) ^ 7 = 1 / 128 ∧ 1982 - 1950 = 2014 - 1982,
    verdict := .computed eroom_rate,
    note := "The constant rate shows no break when American indefinite optimism began in 1982; the decline started inside the definite-optimist era. The book dates biology's turn to chance from 1928, which keeps this consistent, but the figure is weak evidence for the post-1982 story." },
  -- Is Indefinite Optimism Even Possible?
  { id := "ch06.no-saving", chapter := .ch 6, section_ := "Is Indefinite Optimism Even Possible?",
    text := "Saving households could expect money later and investing companies new wealth, but U.S. households save almost nothing and companies let cash pile up for want of plans.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch06.cash-pile-vs-payouts", chapter := .ch 6, section_ := "Is Indefinite Optimism Even Possible?",
    text := "Companies let cash pile up on their balance sheets; earlier, the book has companies pay out free cash flow as dividends and buybacks.",
    kind := .argument,
    reading := "A model where free cash flow is split into a payout and retained cash, both positive.",
    prop := payOutAndHoard, verdict := .witnessed payOutAndHoard_holds,
    note := "No contradiction: a company can do both, or different companies can." },
  { id := "ch06.other-three-work", chapter := .ch 6, section_ := "Is Indefinite Optimism Even Possible?",
    text := "The other three views can work: definite optimism builds the future it envisions, definite pessimism copies, and indefinite pessimism fulfils itself because low expectations are easily met.",
    kind := .argument,
    reading := "'Works' read uniformly as 'the forecast comes true'. For indefinite pessimism: with outcomes x_i of chance p_i, the chance that the outcome reaches the expectation e can only rise as e falls.",
    prop := lowBarMet, verdict := .proved lowBarMet_holds,
    note := "Holds, but 'works' then means only that the forecast is not disappointed, not that outcomes are good." },
  { id := "ch06.unsustainable", chapter := .ch 6, section_ := "Is Indefinite Optimism Even Possible?",
    text := "Indefinite optimism seems inherently unsustainable: how can the future get better if no one plans for it?",
    kind := .argument,
    reading := "Premise: improvement needs at least one planner. The sentence assumes no one plans, and then the conclusion follows (the repair). The chapter applies it to America, where indefinite optimism has 'dominated' since 1982. As applied: in any society where planners are fewer than half, the future cannot improve.",
    prop := majorityIdleBlocksProgress,
    verdict := .repaired nobodyPlansBlocksProgress majorityIdleBlocksProgress_refuted nobodyPlansBlocksProgress_holds,
    flaw := some .composition, minor := true,
    note := "Minor. It is valid if everyone holds the attitude; where the attitude only dominates, the few who plan, such as the book's own Jobs and Zuckerberg, can still make the future better." },
  { id := "ch06.evolution", chapter := .ch 6, section_ := "Is Indefinite Optimism Even Possible?",
    text := "Progress without planning is what we call evolution: Darwin wrote that life tends to progress with nobody intending it; each living thing is a random variation and the best ones win.",
    kind := .argument,
    reading := "Variation plus selection: each generation keeps the new variant only if it is fitter. Whatever the variants are, fitness never falls from one generation to the next.",
    prop := selectionProgress, verdict := .proved selectionProgress_holds },
  { id := "ch06.planner-vs-evolution", chapter := .ch 6, section_ := "Is Indefinite Optimism Even Possible?",
    text := "The book accepts evolution as progress without planning in biology but doubts it extends to society or business.",
    kind := .argument,
    reading := "Two domains in one model: biology with no planners improving by selection, and business where improvement needs a planner.",
    prop := plannerVsEvolution, verdict := .witnessed plannerVsEvolution_holds,
    note := "Consistent only with the planning premise of ch06.unsustainable restricted to business and society. Markets also select (failing firms exit), so the restriction leans on the local-maximum argument (ch06.local-max)." },
  { id := "ch06.darwin-metaphors", chapter := .ch 6, section_ := "Is Indefinite Optimism Even Possible?",
    text := "As Newton cannot explain black holes, Darwin may not explain business; yet journalists write of 'Digital Darwinism', and Silicon Valley tells founders to build a lean startup, ship a minimum viable product and iterate. Leanness is a method, not a goal.",
    kind := .empirical, reading := "Recorded as assumptions; the Newton comparison is an analogy, not an argument.",
    prop := True, verdict := .premise },
  { id := "ch06.local-max", chapter := .ch 6, section_ := "Is Indefinite Optimism Even Possible?",
    text := "Small changes to existing things might lead to a local maximum, but they will not help you find the global maximum.",
    kind := .argument,
    reading := "A landscape f on the integers; a small change moves to a higher neighbour (±1) if there is one. As read: whatever the landscape and the starting point, small steps never reach the global maximum. On the single peak f(x) = −x², three steps from 3 reach it; on a two-peaked landscape they can stall for ever at the lower peak.",
    prop := smallStepsNeverGlobal,
    verdict := .repaired smallStepsCanStall smallStepsNeverGlobal_refuted smallStepsCanStall_holds,
    flaw := some .nonSequitur, minor := true,
    note := "Minor. The metaphor assumes a rugged landscape, where the nearest peak need not be the highest; on a single-peaked landscape small steps do reach the top, and the book does not argue that business landscapes are rugged." },
  { id := "ch06.iteration-not-zero-to-one", chapter := .ch 6, section_ := "Is Indefinite Optimism Even Possible?",
    text := "Iteration without a bold plan will not take you from 0 to 1.",
    kind := .argument,
    reading := "In the book's usage iteration is 1-to-n work on what already exists, so the sentence restates that usage; recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "In the book's usage, iteration is 1-to-n work on what already exists. Whether long chains of small steps can reach something new is the local-maximum question flagged at ch06.local-max." },
  { id := "ch06.company-needs-plan", chapter := .ch 6, section_ := "Is Indefinite Optimism Even Possible?",
    text := "A company is the strangest place for an indefinite optimist: why expect your business to succeed without a plan?",
    kind := .argument,
    reading := "One agent: if success needs a planner and the founder does not plan, the company cannot succeed.",
    prop := companyNeedsPlan, verdict := .proved companyNeedsPlan_holds,
    note := "Valid where the collective version is not: for one agent, 'I do not plan' and 'nobody plans' coincide." },
  { id := "ch06.design-beats-iteration", chapter := .ch 6, section_ := "Is Indefinite Optimism Even Possible?",
    text := "Darwinism may suit other contexts, but in startups intelligent design works best.",
    kind := .argument,
    reading := "A designer who knows the landscape picks its global peak, which is at least as high as any point iteration reaches; that half holds by the definition of a global peak. What is checked is the other half: a model where the designer's map (peak at 3) is wrong and design lands below the local peak that iteration reaches on the true two-peaked landscape.",
    prop := designNeedsTrueMap, verdict := .witnessed designNeedsTrueMap_holds,
    note := "Design wins when the planner's picture is right, which is what 'definite' assumes. With a wrong map, iteration on the two-peaked landscape reaches 1 while design lands on 0." },
  -- The Return of Design
  { id := "ch06.jobs-design", chapter := .ch 6, section_ := "The Return of Design",
    text := "Every great entrepreneur is first a designer; the greatest thing Jobs designed was his business, with multi-year plans for new products. Analysts dismissed the October 2001 iPod, which Jobs planned as the first post-PC device; Apple's stock chart shows the harvest.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise,
    note := "The stock chart is not in the text available here." },
  { id := "ch06.design-evidence", chapter := .ch 6, section_ := "The Return of Design",
    text := "Jobs saw that you change the world through careful planning, not focus groups or copying; in startups intelligent design works best.",
    kind := .argument,
    reading := "Founders split by planned or not and won or lost (shares a, b, c, d). The book's evidence is winners who planned. As read: if nine in ten winners planned, planners win more often than non-planners.",
    prop := planWinnersShowPlanWorks,
    verdict := .repaired baseRateDecides planWinnersShowPlanWorks_refuted baseRateDecides_holds,
    flaw := some .survivorship,
    note := "If 90% of all founders plan, 90% of winners planned even when planning changes nothing (both groups win 1 time in 10). Planners are over-represented among winners exactly when they win more often, and the book shows only winners. Its own failed bold plan, Reber's, is the kind of case the comparison needs." },
  { id := "ch06.acquisition-dilemma", chapter := .ch 6, section_ := "The Return of Design",
    text := "A buyer almost always offers too much or too little: founders sell only when they have run out of plans, so the buyer overpaid; founders with plans refuse, so the offer was too low.",
    kind := .argument,
    reading := "A bid has the founder's value, the value to the buyer and the offer; the founder sells iff the offer is at least her value. As read: every sale overpays and every refusal means the offer was too low.",
    prop := tooMuchOrTooLittle,
    verdict := .repaired tooMuchOrTooLittleIfNoSynergy tooMuchOrTooLittle_refuted tooMuchOrTooLittleIfNoSynergy_holds,
    flaw := some .nonSequitur,
    note := "The 'too low' half is true by definition. The 'too much' half needs the company to be worth no more to the buyer than to its founder; with synergies (founder 1, buyer 2, offer 1.5) both sides gain. 'Almost always' softens the claim but does not supply the premise." },
  { id := "ch06.yahoo-facebook", chapter := .ch 6, section_ := "The Return of Design",
    text := "In July 2006 Yahoo offered $1 billion for Facebook; Thiel wanted to consider it, but Zuckerberg called the board meeting a formality: they would not sell.",
    kind := .empirical, reading := "Recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch06.definite-underrated", chapter := .ch 6, section_ := "The Return of Design",
    text := "Long-term planning is undervalued: a business with a good definite plan will always be underrated in a world that sees the future as random.",
    kind := .argument,
    reading := "Recorded as an assumption. Model: a market that sees the future as random prices every business at the same success chance qbar, so a business whose plan really gives it q > qbar is priced at qbar·v against a value of q·v. Given that premise the conclusion is immediate, so Lean adds nothing.",
    prop := True, verdict := .premise,
    note := "Follows at once from its premise, which is the substance: that the plan really raises the odds above the market's average, which ch06.design-evidence finds the book has not shown." },
  -- You Are Not a Lottery Ticket
  { id := "ch06.cultural-revolution", chapter := .ch 6, section_ := "You Are Not a Lottery Ticket",
    text := "The West needs a cultural revolution to return to a definite future: displace Rawls, persuade Gladwell, drive out pollsters. Those crowded fields are very hard to change.",
    kind := .normative, reading := "Recorded as the book's program.",
    prop := True, verdict := .premise },
  { id := "ch06.startup-mastery", chapter := .ch 6, section_ := "You Are Not a Lottery Ticket",
    text := "A startup is the largest endeavor over which you can have definite mastery and agency over a small, important part of the world.",
    kind := .empirical, reading := "Read as a claim about today.",
    prop := True, verdict := .premise,
    note := "The chapter's own Manhattan Project and Apollo were larger mastered endeavors; the book says government can no longer mount them." },
  { id := "ch06.not-a-lottery-ticket", chapter := .ch 6, section_ := "You Are Not a Lottery Ticket",
    text := "Reject the unjust tyranny of Chance: you are not a lottery ticket.",
    kind := .argument,
    reading := "A lottery ticket's odds do not depend on what its holder does. A model of a person whose odds depend on action (1/2 against 1/10, our figures) and who is not a ticket, even though no action makes success certain.",
    prop := notTicket, verdict := .witnessed notTicket_holds,
    note := "Not being a lottery ticket needs only that action changes the odds, not that it controls the outcome. Later chapters' power law, where a few companies bring most of the returns, is checked across chapters." },
  { id := "ch06.consistent", chapter := .ch 6, section_ := "You Are Not a Lottery Ticket",
    text := "The premises the chapter's arguments use hold together.",
    kind := .argument,
    reading := "One model: a first success raises the odds of a second; business progress needs a planner, at most one in three plans, and someone does; the book's eras do not clash; a definite plan raises the odds above the market's average; companies both pay out and keep cash; China outgrows the rich world for ten years and never catches up; a founder values her company above the bidder; and success odds depend on action but stay between 0 and 1.",
    prop := ∃ w : World, w.premises, verdict := .witnessed consistent_holds }
]

end

end ZeroToLean.Ch06
