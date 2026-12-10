import Mathlib
import ZeroToLean.Core

/-!
# Chapter 2: Party Like It's 1999

Concepts: finding a contrarian truth behind a delusion, bubbles seen in retrospect, the
1990s timeline and its figures, the "indirect proof" that the internet was the only way
forward, the anti-business model, PayPal's paid growth and path to profit, the Nasdaq crash,
and the four dot-com lessons against Thiel's four opposite principles.
-/

namespace ZeroToLean.Ch02

/-! ## Delusions and contrarian truths -/

/-- If all but a share `ε` believe `x` and `x` is false, then not-x is true and at most `ε`
believe it (nobody believes both). -/
theorem delusion_reveals_truth (x : Prop) (pro con ε : ℝ) (hsum : pro + con ≤ 1)
    (hmost : 1 - ε ≤ pro) (hfalse : ¬x) : ¬x ∧ con ≤ ε :=
  ⟨hfalse, by linarith⟩

/-- The negation of a false belief is true; a contrary of it need not be. -/
theorem negation_vs_contrary :
    (∀ x y : Prop, (y ↔ ¬x) → ¬x → y) ∧ ¬∀ x y : Prop, ¬(x ∧ y) → ¬x → y :=
  ⟨fun _ _ h hx => h.mpr hx, fun h => h False False (fun h => h.1) id⟩

/-- Literal: nobody sees a conventional belief as wrong before it collapses. -/
def onlyInRetrospect {A : Type} (seesWrong : A → ℕ → Prop) (collapse : ℕ) : Prop :=
  ∀ a t, seesWrong a t → collapse ≤ t

/-- The chapter's hope: someone identifies a delusion before it collapses. -/
def identifiedEarly {A : Type} (seesWrong : A → ℕ → Prop) (collapse : ℕ) : Prop :=
  ∃ a t, t < collapse ∧ seesWrong a t

/-- Charitable: only the crowd sees it only in retrospect. -/
def crowdOnlyInRetrospect {A : Type} (crowd : A → Prop) (seesWrong : A → ℕ → Prop)
    (collapse : ℕ) : Prop :=
  ∀ a t, crowd a → seesWrong a t → collapse ≤ t

theorem retrospect_literal_clash {A : Type} (s : A → ℕ → Prop) (c : ℕ) :
    ¬(onlyInRetrospect s c ∧ identifiedEarly s c) := by
  rintro ⟨h1, a, t, ht, hs⟩
  have := h1 a t hs
  omega

theorem retrospect_reconciled : ∃ (crowd : Bool → Prop) (s : Bool → ℕ → Prop) (c : ℕ),
    crowdOnlyInRetrospect crowd s c ∧ identifiedEarly s c ∧ ∃ a, crowd a := by
  refine ⟨fun a => a = false, fun a t => a = true ∨ 5 ≤ t, 5, ?_,
    ⟨true, 0, by norm_num, Or.inl rfl⟩, false, rfl⟩
  intro a t ha hs
  subst ha
  rcases hs with h | h
  · exact absurd h (by decide)
  · exact h

/-! ## Dates and figures -/

/-- A month as a count: year × 12 + month. -/
def month (y m : ℕ) : ℕ := y * 12 + m

/-- The chapter's dated events, in the order the book gives them: Berlin Wall (11/1989),
recession (mid-1990), end of downturn (3/1991), unemployment peak (7/1992), Mosaic (11/1993),
Navigator (late 1994), Navigator at 20% (1/1995), Netscape IPO (8/1995), Yahoo IPO (4/1996),
Greenspan (12/1996), Amazon IPO (5/1997), Asian crisis (7/1997), spring 1998, ruble crisis
(8/1998), mania begins (9/1998), euro (1/1999), PayPal email product (fall 1999), WSJ story
(2/2000), Nasdaq peak and PayPal round (3/2000), Nasdaq at 3,321 (4/2000), euro intervention
(mid-2000), Nasdaq bottom (10/2002). -/
def timeline : List ℕ :=
  [month 1989 11, month 1990 6, month 1991 3, month 1992 7, month 1993 11, month 1994 12,
   month 1995 1, month 1995 8, month 1996 4, month 1996 12, month 1997 5, month 1997 7,
   month 1998 4, month 1998 8, month 1998 9, month 1999 1, month 1999 10, month 2000 2,
   month 2000 3, month 2000 4, month 2000 7, month 2002 10]

theorem timeline_ordered : timeline.Pairwise (· < ·) := by
  decide

/-! ## The indirect proof -/

inductive Way
  | oldEconomy
  | internet
  | otherTech

/-- As stated: something must work; none of the listed alternatives other than the internet
works; therefore the internet works. -/
def eliminationAsStated : Prop :=
  ∀ (O : Type) (listed : Set O) (internet : O) (works : O → Prop),
    (∃ o, works o) → (∀ o ∈ listed, o ≠ internet → ¬works o) → works internet

/-- With the missing premise: the list of alternatives is exhaustive. -/
def eliminationExhaustive : Prop :=
  ∀ (O : Type) (listed : Set O) (internet : O) (works : O → Prop), (∀ o, o ∈ listed) →
    (∃ o, works o) → (∀ o ∈ listed, o ≠ internet → ¬works o) → works internet

theorem elimination_refuted : ¬eliminationAsStated := by
  intro h
  have := h Way {Way.oldEconomy, Way.internet} Way.internet (fun o => o = Way.otherTech)
    ⟨Way.otherTech, rfl⟩ (by
      intro o ho hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho
      rcases ho with rfl | rfl
      · simp
      · exact absurd rfl hne)
  simp at this

theorem elimination_exhaustive : eliminationExhaustive := by
  rintro O listed internet works hall ⟨o, ho⟩ hnot
  by_contra hi
  by_cases hoi : o = internet
  · exact hi (hoi ▸ ho)
  · exact hnot o (hall o) hoi ho

/-! ## Mania -/

/-- Price `p` above fundamental value `v` (the market is irrational), yet buying is rational
for an individual who expects to resell at `q > p`, e.g. after adding ".com" doubles it. -/
theorem irrationality_rational : ∃ p v q : ℝ, v < p ∧ p < q ∧ q = 2 * p :=
  ⟨2, 1, 4, by norm_num, by norm_num, by norm_num⟩

/-- Calling the market crazy in spring 1998 was misplaced; the mania from September 1998
on was unsustainable. The two judgments are about different periods. -/
theorem judgments_by_period : ∃ rational : ℕ → Prop, rational (month 1998 4) ∧
    ∀ t, month 1998 9 ≤ t → t ≤ month 2000 3 → ¬rational t :=
  ⟨fun t => t < month 1998 9, by norm_num [month], fun _ h1 _ h2 => absurd h2 (not_lt.mpr h1)⟩

/-- Profit with `N` users, each bringing lifetime fees `fee`, costing `cost` to serve and
`cac` to acquire, minus a fixed cost `F`. -/
def profitAt (N fee cost cac F : ℝ) : ℝ := N * (fee - cost - cac) - F

/-- The anti-business model: with a negative margin per user, each new user deepens the loss. -/
theorem antibusiness_loses_more (N fee cost cac F : ℝ) (h : fee < cost + cac) :
    profitAt (N + 1) fee cost cac F < profitAt N fee cost cac F := by
  unfold profitAt
  have : (N + 1) * (fee - cost - cac) - F = (N * (fee - cost - cac) - F) + (fee - cost - cac) := by
    ring
  rw [this]
  linarith

/-! ## PayPal -/

/-- Sign-up bonuses: $10 to every new user and $10 to the referrer of each of the `k`
referred users. -/
def bonusTotal (n k : ℝ) : ℝ := 10 * n + 10 * k

theorem bonus_bounds (n k : ℝ) (hk0 : 0 ≤ k) (hkn : k ≤ n) :
    10 * n ≤ bonusTotal n k ∧ bonusTotal n k ≤ 20 * n := by
  unfold bonusTotal
  constructor <;> linarith

/-- When every new user came by referral, the bonuses cost $20 per user. -/
theorem bonus_all_referred (n : ℝ) : bonusTotal n n = 20 * n := by
  unfold bonusTotal; ring

/-- Users growing by a factor `r` each period. -/
def users (N0 r : ℝ) (t : ℕ) : ℝ := N0 * r ^ t

/-- Bonus spending in period `t`: `b` dollars per new user. -/
def bonusCost (b N0 r : ℝ) (t : ℕ) : ℝ := b * (users N0 r (t + 1) - users N0 r t)

/-- Exponential user growth paid per user means exponentially growing cost. -/
theorem cost_grows_exponentially (b N0 r : ℝ) (t : ℕ) :
    bonusCost b N0 r (t + 1) = r * bonusCost b N0 r t := by
  unfold bonusCost users
  ring

/-- Scale alone: any positive fee gives profit at some scale. False: see below. -/
def smallFeeProfitable : Prop :=
  ∀ fee cost cac F : ℝ, 0 < fee → ∃ N, 0 ≤ N ∧ 0 < profitAt N fee cost cac F

/-- With a positive margin: lifetime fees per user exceed the cost to serve and acquire. -/
def profitableIfMarginPositive : Prop :=
  ∀ fee cost cac F : ℝ, cost + cac < fee → ∃ N0 : ℝ, ∀ N, N0 ≤ N → 0 < profitAt N fee cost cac F

theorem small_fee_not_enough : ¬smallFeeProfitable := by
  intro h
  obtain ⟨N, hN, hp⟩ := h 1 1 10 1 one_pos
  unfold profitAt at hp
  have : N * (1 - 1 - 10) - 1 = -10 * N - 1 := by ring
  rw [this] at hp
  linarith

theorem positive_margin_profits : profitableIfMarginPositive := by
  intro fee cost cac F h
  have hm : 0 < fee - cost - cac := by linarith
  refine ⟨(|F| + 1) / (fee - cost - cac), fun N hN => ?_⟩
  have h1 : (|F| + 1) / (fee - cost - cac) * (fee - cost - cac) = |F| + 1 :=
    div_mul_cancel₀ _ hm.ne'
  have h2 : (|F| + 1) / (fee - cost - cac) * (fee - cost - cac) ≤ N * (fee - cost - cac) :=
    mul_le_mul_of_nonneg_right hN hm.le
  have h3 := le_abs_self F
  unfold profitAt
  linarith

/-- PayPal against the anti-business model: a positive margin turns profitable at scale; a
negative margin loses more with every user. -/
theorem paypal_vs_antibusiness :
    profitableIfMarginPositive ∧
      (∀ N fee cost cac F : ℝ, fee < cost + cac →
        profitAt (N + 1) fee cost cac F < profitAt N fee cost cac F) :=
  ⟨positive_margin_profits, antibusiness_loses_more⟩

/-! ## The four lessons and the four principles -/

/-- The dogma's inference: "Grand visions inflated the bubble, so no grand vision should be
indulged." -/
def lesson1Inference : Prop :=
  ∀ (V : Type) (grand harmful : V → Prop), (∃ v, grand v ∧ harmful v) → ∀ v, grand v → harmful v

theorem lesson1Inference_false : ¬lesson1Inference := by
  intro h
  have := h Bool (fun _ => True) (fun b => b = true) ⟨true, trivial, rfl⟩ false trivial
  simp at this

inductive Channel
  | bubbleAds
  | salesForce
  | viral

/-- The dogma's inference: "Bubble-era advertising was wasteful, so the only sustainable growth
is viral." -/
def lesson4Inference : Prop :=
  ∀ (wasteful sustainable : Channel → Prop), wasteful .bubbleAds →
    ∀ c, sustainable c → c = .viral

theorem lesson4Inference_false : ¬lesson4Inference := by
  intro h
  have := h (fun c => c = .bubbleAds) (fun c => c ≠ .bubbleAds) rfl .salesForce (by simp)
  simp at this

/-- Lesson 1, safety part: incremental steps are the only safe path. -/
def lesson1Safety (safeBold safeInc : Prop) : Prop := safeInc ∧ ¬safeBold

/-- Lesson 1, advice: incremental is better than bold. -/
def lesson1Norm (vBold vInc : ℝ) : Prop := vBold < vInc

/-- Principle 1: it is better to risk boldness than triviality. -/
def principle1 (vBold vInc : ℝ) : Prop := vInc < vBold

theorem pair1 :
    (∀ vBold vInc : ℝ, ¬(lesson1Norm vBold vInc ∧ principle1 vBold vInc)) ∧
      (∃ vBold vInc : ℝ, ¬lesson1Norm vBold vInc ∧ ¬principle1 vBold vInc) ∧
      (∃ (safeBold safeInc : Prop) (vBold vInc : ℝ),
        lesson1Safety safeBold safeInc ∧ principle1 vBold vInc) := by
  refine ⟨fun a b h => ?_, ⟨0, 0, ?_, ?_⟩, ⟨False, True, 1, 0, ⟨trivial, id⟩, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := h
    unfold lesson1Norm at h1
    unfold principle1 at h2
    linarith
  · norm_num [lesson1Norm]
  · norm_num [principle1]
  · norm_num [principle1]

/-- Lesson 2: no plan (`vNo`) is at least as good as any plan. -/
def lesson2 (vNo : ℝ) (vPlan : ℕ → ℝ) : Prop := ∀ p, vPlan p ≤ vNo

/-- Principle 2: a bad plan beats no plan. -/
def principle2 (vNo vBad : ℝ) : Prop := vNo < vBad

theorem pair2 :
    (∀ (vNo : ℝ) (vPlan : ℕ → ℝ), ¬(lesson2 vNo vPlan ∧ principle2 vNo (vPlan 0))) ∧
      (∃ (vNo : ℝ) (vPlan : ℕ → ℝ), ¬lesson2 vNo vPlan ∧ ¬principle2 vNo (vPlan 0)) := by
  refine ⟨fun vNo vPlan h => ?_, ⟨0, fun p => if p = 0 then (-1 : ℝ) else 1, fun h => ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := h
    have := h1 0
    unfold principle2 at h2
    linarith
  · have := h 1
    norm_num at this
  · norm_num [principle2]

inductive Market
  | competitive
  | new

/-- Lesson 3: build by improving on what competitors already sell. -/
def lesson3 (choice : Market) : Prop := choice = .competitive

/-- Principle 3: competitive markets destroy profits. -/
def principle3 (profit : Market → ℝ) : Prop := profit .competitive ≤ 0

/-- The chapter's opening premise: companies exist to make money. -/
def makesMoney (profit : Market → ℝ) (choice : Market) : Prop := 0 < profit choice

theorem pair3 :
    (∀ (profit : Market → ℝ) (choice : Market),
        ¬(lesson3 choice ∧ principle3 profit ∧ makesMoney profit choice)) ∧
      (∃ (profit : Market → ℝ) (choice : Market), lesson3 choice ∧ principle3 profit) ∧
      (∃ (profit : Market → ℝ) (choice : Market), ¬lesson3 choice ∧ ¬principle3 profit) := by
  refine ⟨fun profit choice h => ?_, ⟨fun _ => 0, .competitive, rfl, ?_⟩,
    ⟨fun _ => 1, .new, ?_, ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := h
    unfold lesson3 at h1
    unfold principle3 at h2
    unfold makesMoney at h3
    rw [h1] at h3
    linarith
  · norm_num [principle3]
  · simp [lesson3]
  · norm_num [principle3]

/-- A price survives competition if no rival can undercut it and still sell above unit cost. -/
def survives (c p : ℝ) : Prop := ¬∃ p', c < p' ∧ p' < p

theorem competition_destroys_profit (c p q : ℝ) (hq : 0 ≤ q) (h : survives c p) :
    (p - c) * q ≤ 0 := by
  have hp : p ≤ c := by
    by_contra hlt
    have hlt' : c < p := not_le.mp hlt
    exact h ⟨(p + c) / 2, by linarith, by linarith⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) hq]

/-- Lesson 4: product matters more than sales. -/
def lesson4 (wSales wProduct : ℝ) : Prop := wSales < wProduct

/-- Principle 4: sales matters just as much as product. -/
def principle4 (wSales wProduct : ℝ) : Prop := wSales = wProduct

theorem pair4 :
    (∀ s p : ℝ, ¬(lesson4 s p ∧ principle4 s p)) ∧ (∃ s p : ℝ, ¬lesson4 s p ∧ ¬principle4 s p) := by
  refine ⟨fun s p h => ?_, ⟨2, 1, ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := h
    unfold lesson4 at h1
    unfold principle4 at h2
    rw [h2] at h1
    exact lt_irrefl _ h1
  · norm_num [lesson4]
  · norm_num [principle4]

/-- Two statements are contraries when they cannot both be true. -/
def contraries (L P : Prop) : Prop := ¬(L ∧ P)

/-- Rejecting the four lessons together does not make the four opposites true, and does not
even make each lesson false. -/
theorem not_automatically_true :
    (¬∀ L1 L2 L3 L4 P1 P2 P3 P4 : Prop, contraries L1 P1 → contraries L2 P2 →
        contraries L3 P3 → contraries L4 P4 → ¬(L1 ∧ L2 ∧ L3 ∧ L4) → (P1 ∧ P2 ∧ P3 ∧ P4)) ∧
      (¬∀ L1 L2 : Prop, ¬(L1 ∧ L2) → ¬L2) := by
  refine ⟨fun h => ?_, fun h => h False True (fun h => h.1) trivial⟩
  exact (h False True True True False False False False (fun h => h.1) (fun h => h.2)
    (fun h => h.2) (fun h => h.2) (fun h => h.1)).1

/-- A stance on one question: what the crowd believes, what I believe, and whether my belief
came from evidence rather than from the crowd. -/
structure Stance where
  crowd : Bool
  mine : Bool
  fromEvidence : Bool

/-- Sense 1: contrarian = disagreeing with the crowd. -/
def contrarianOpposes (s : Stance) : Prop := s.mine ≠ s.crowd

/-- Sense 2: contrarian = forming beliefs independently of the crowd. -/
def contrarianIndependent (s : Stance) : Prop := s.fromEvidence = true

def thinksForSelf (s : Stance) : Prop := s.fromEvidence = true

theorem thinking_for_self_literal : ¬∀ s : Stance, thinksForSelf s → contrarianOpposes s := by
  intro h
  exact h ⟨true, true, true⟩ rfl rfl

theorem thinking_for_self_repaired :
    (∀ s : Stance, thinksForSelf s → contrarianIndependent s) ∧
      (∃ s : Stance, contrarianOpposes s ∧ ¬contrarianIndependent s) :=
  ⟨fun _ h => h, ⟨⟨true, false, false⟩, by simp [contrarianOpposes],
    by simp [contrarianIndependent]⟩⟩

/-- Peak of insanity and peak of clarity: prices far above value while the forecast of what
technology was needed was right. -/
theorem insanity_and_clarity : ∃ price value need forecast : ℝ, 2 * value < price ∧ forecast = need :=
  ⟨3, 1, 5, 5, by norm_num, rfl⟩

/-! ## One model for the chapter's premises -/

structure Model where
  eps : ℝ
  pro : ℝ
  con : ℝ
  price : ℝ
  value : ℝ
  resale : ℝ
  fee : ℝ
  cost : ℝ
  cac : ℝ
  growth : ℝ
  unitCost : ℝ
  survivingPrice : ℝ
  vBold : ℝ
  vInc : ℝ
  vNoPlan : ℝ
  vBadPlan : ℝ
  vGoodPlan : ℝ
  profitCompete : ℝ
  profitNew : ℝ
  wSales : ℝ
  wProduct : ℝ

/-- The premises together: a delusion held by all but `eps`; prices above value with a higher
expected resale; PayPal's positive unit margin and growth; competitive prices at cost; and
Thiel's four principles with the bridge "companies exist to make money" (choose the new
market, which pays). -/
def premises (m : Model) : Prop :=
  0 ≤ m.con ∧ m.pro + m.con ≤ 1 ∧ 1 - m.eps ≤ m.pro ∧
  m.value < m.price ∧ m.price < m.resale ∧
  m.cost + m.cac < m.fee ∧ 1 < m.growth ∧
  m.survivingPrice ≤ m.unitCost ∧
  principle1 m.vBold m.vInc ∧ principle2 m.vNoPlan m.vBadPlan ∧ m.vBadPlan ≤ m.vGoodPlan ∧
  m.profitCompete ≤ 0 ∧ 0 < m.profitNew ∧
  principle4 m.wSales m.wProduct

theorem premises_consistent : ∃ m : Model, premises m := by
  refine ⟨⟨1 / 10, 9 / 10, 1 / 20, 2, 1, 4, 20, 2, 10, 2, 1, 1, 1, 0, 0, 1, 2, 0, 1, 1, 1⟩, ?_⟩
  norm_num [premises, principle1, principle2, principle4]

/-! ## The ledger -/

open ZeroToLean in
def ledger : List Claim := [
  { id := "ch02.what-everybody-agrees", chapter := .ch 2, section_ := "Party Like It's 1999",
    text := "Start with what everybody agrees on: if you can identify a delusional popular belief, the contrarian truth lies behind it.",
    kind := .argument,
    reading := "'Delusional' = false and held by all but a share ε; the truth behind it is its negation; nobody believes both.",
    prop := ∀ (x : Prop) (pro con ε : ℝ), pro + con ≤ 1 → 1 - ε ≤ pro → ¬x → ¬x ∧ con ≤ ε,
    verdict := .proved delusion_reveals_truth,
    note := "Valid when 'what lies behind' is the negation. It is then a truth few hold; whether it is important is a separate question." },
  { id := "ch02.madness-of-crowds", chapter := .ch 2, section_ := "Party Like It's 1999",
    text := "Nietzsche: madness is rare in individuals but the rule in groups, parties, nations and ages.",
    kind := .empirical, reading := "A quoted generalization; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.companies-make-money", chapter := .ch 2, section_ := "Party Like It's 1999",
    text := "Companies exist to make money, not to lose it.",
    kind := .normative, reading := "Recorded as an assumption. Used below as the bridge that turns 'competitive markets destroy profits' into advice.",
    prop := True, verdict := .premise },
  { id := "ch02.page-views", chapter := .ch 2, section_ := "Party Like It's 1999",
    text := "In the late 1990s, losses were described as investments, and the 'New Economy' treated page views as a better metric than profit.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.bubble-retrospect", chapter := .ch 2, section_ := "Party Like It's 1999",
    text := "Conventional beliefs only ever come to look arbitrary and wrong in retrospect; when one collapses we call it a bubble.",
    kind := .argument,
    reading := "Literal: nobody sees the belief as wrong before it collapses. Charitable: the crowd does not. Tested against the chapter's hope of spotting a delusion early (and Greenspan's 1996 warning, and PayPal knowing the boom would end).",
    prop := (∀ (A : Type) (s : A → ℕ → Prop) (c : ℕ), ¬(onlyInRetrospect s c ∧ identifiedEarly s c)) ∧
      ∃ (crowd : Bool → Prop) (s : Bool → ℕ → Prop) (c : ℕ),
        crowdOnlyInRetrospect crowd s c ∧ identifiedEarly s c ∧ ∃ a, crowd a,
    verdict := .witnessed ⟨fun _ s c => retrospect_literal_clash s c, retrospect_reconciled⟩,
    note := "Read literally ('anyone'), it contradicts the chapter's own method of identifying a delusion before it pops. Read as 'the crowd sees it only in retrospect', both hold; we take that reading." },
  { id := "ch02.distortions-persist", chapter := .ch 2, section_ := "Party Like It's 1999",
    text := "The internet craze was the biggest bubble since 1929, and the lessons drawn from it still distort thinking about technology.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.question-the-past", chapter := .ch 2, section_ := "Party Like It's 1999",
    text := "The first step to thinking clearly is to question what we think we know about the past.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.nineties-image", chapter := .ch 2, section_ := "A Quick History of the '90s",
    text := "We remember the 1990s as prosperous and optimistic, but many of those years were not cheerful.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.timeline", chapter := .ch 2, section_ := "A Quick History of the '90s",
    text := "The chapter's dated events, from the fall of the Berlin Wall in November 1989 to the Nasdaq bottom in October 2002.",
    kind := .numeric,
    reading := "A model: each event as year × 12 + month, with vague dates placed at one month ('mid' = June/July, 'late' = October to December, 'spring' = April, 'fall 1999' = October). In it the chapter's dates fall in the order the chapter tells them. This shows the dates fit together, not that they are right.",
    prop := timeline.Pairwise (· < ·),
    verdict := .witnessed timeline_ordered },
  { id := "ch02.mania-18-months", chapter := .ch 2, section_ := "A Quick History of the '90s",
    text := "Dot-com mania lasted 18 months, from September 1998 to March 2000.",
    kind := .numeric,
    reading := "Months between September 1998 and March 2000.",
    prop := month 2000 3 - month 1998 9 = 18,
    verdict := .computed (by decide),
    note := "The figure appears twice in the chapter and agrees with the dates both times." },
  { id := "ch02.early-nineties-downturn", chapter := .ch 2, section_ := "A Quick History of the '90s",
    text := "Euphoria after the Berlin Wall fell was short-lived: recession by mid-1990, a slow recovery, unemployment rising until July 1992.",
    kind := .empirical, reading := "Recorded as an assumption; the dates are checked for order in ch02.timeline.",
    prop := True, verdict := .premise },
  { id := "ch02.malaise", chapter := .ch 2, section_ := "A Quick History of the '90s",
    text := "1992–1994 was a time of malaise; Ross Perot won nearly 20% of the vote in 1992, the best third-party result since 1912.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.sluggish-valley", chapter := .ch 2, section_ := "A Quick History of the '90s",
    text := "Silicon Valley felt sluggish: Japan seemed to be winning in semiconductors, commercial internet use was restricted until late 1992, and economics was Stanford's top major in 1985.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.navigator-share", chapter := .ch 2, section_ := "A Quick History of the '90s",
    text := "Navigator went from about 20% of the browser market in January 1995 to almost 80% within a year.",
    kind := .numeric,
    reading := "Recorded as an assumption. The book prints no figure derived from the two shares, so there is nothing to recompute.",
    prop := True, verdict := .premise,
    note := "Our arithmetic: the two shares imply a fourfold rise, 60 percentage points." },
  { id := "ch02.netscape-ipo", chapter := .ch 2, section_ := "A Quick History of the '90s",
    text := "Netscape went public in August 1995 without profits; within five months its stock rose from $28 to $174.",
    kind := .numeric,
    reading := "Recorded as an assumption. The book prints no figure derived from the two prices, so there is nothing to recompute.",
    prop := True, verdict := .premise,
    note := "Our arithmetic: 174 / 28 is about 6.2, a gain of over 500% in five months." },
  { id := "ch02.yahoo-amazon", chapter := .ch 2, section_ := "A Quick History of the '90s",
    text := "Yahoo went public in April 1996 at $848 million and Amazon in May 1997 at $438 million; by spring 1998 each stock had more than quadrupled.",
    kind := .numeric,
    reading := "Recorded as an assumption. The book prints no figure derived from the valuations, so there is nothing to recompute.",
    prop := True, verdict := .premise,
    note := "Our arithmetic: if share counts stayed the same, quadrupled prices mean values above $3.39 billion for Yahoo and $1.75 billion for Amazon by spring 1998." },
  { id := "ch02.crazy-misplaced", chapter := .ch 2, section_ := "A Quick History of the '90s",
    text := "Concluding by spring 1998 that the market had gone crazy was understandable but misplaced; yet everybody should have known the later mania was unsustainable.",
    kind := .argument,
    reading := "The two judgments are indexed by time: rational before September 1998, unsustainable during the mania. A model shows both can hold.",
    prop := ∃ rational : ℕ → Prop, rational (month 1998 4) ∧
      ∀ t, month 1998 9 ≤ t → t ≤ month 2000 3 → ¬rational t,
    verdict := .witnessed judgments_by_period,
    note := "Looks inconsistent but is not: 'misplaced' concerns 1995–98, 'unsustainable' concerns the mania from September 1998." },
  { id := "ch02.greenspan", chapter := .ch 2, section_ := "A Quick History of the '90s",
    text := "Greenspan warned of 'irrational exuberance' in December 1996, more than three years before the bubble burst.",
    kind := .numeric,
    reading := "Months from December 1996 to March 2000.",
    prop := month 2000 3 - month 1996 12 = 39 ∧ 36 < 39,
    verdict := .computed (by decide),
    note := "39 months, so 'more than three years' holds." },
  { id := "ch02.not-so-irrational", chapter := .ch 2, section_ := "A Quick History of the '90s",
    text := "Tech investors were exuberant, but not clearly irrational, given that the rest of the world was doing badly.",
    kind := .empirical, reading := "A hedged judgment; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.world-crises", chapter := .ch 2, section_ := "A Quick History of the '90s",
    text := "The East Asian crises hit in July 1997; Russia devalued and defaulted in August 1998, and the Dow fell more than 10% in days.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.ltcm", chapter := .ch 2, section_ := "A Quick History of the '90s",
    text := "LTCM lost $4.6 billion in the second half of 1998 and still had over $100 billion in liabilities when the Fed stepped in.",
    kind := .empirical, reading := "Recorded as an assumption; no arithmetic is implied.",
    prop := True, verdict := .premise },
  { id := "ch02.euro", chapter := .ch 2, section_ := "A Quick History of the '90s",
    text := "The euro rose to $1.19 on its first day in January 1999 and sank to $0.83 within two years.",
    kind := .numeric,
    reading := "Recorded as an assumption. The book prints no figure derived from the two prices, so there is nothing to recompute.",
    prop := True, verdict := .premise,
    note := "Our arithmetic: a fall of about 30% from the first-day price." },
  { id := "ch02.indirect-proof", chapter := .ch 2, section_ := "A Quick History of the '90s",
    text := "Nothing else seemed to be working and something had to, so by indirect proof the internet economy was the only way forward.",
    kind := .argument,
    reading := "Proof by elimination: something must work; of the listed options (Old Economy, Asia, Russia, Europe, internet), none but the internet works; so the internet does. We test it without and with the premise that the list is exhaustive.",
    prop := eliminationAsStated,
    verdict := .repaired eliminationExhaustive elimination_refuted elimination_exhaustive,
    flaw := some .falseDilemma, minor := true,
    note := "Minor. Elimination only works if the listed options are all the options, and the passage assumes they are. It reconstructs the investors' view, which Thiel defends; he does not offer it as his own proof." },
  { id := "ch02.mania-scenes", chapter := .ch 2, section_ := "Mania: September 1998–March 2000",
    text := "During the mania, dozens of startups threw launch parties each week, paper millionaires paid in stock, and one grad student ran six companies.",
    kind := .empirical, reading := "Anecdotes; recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch02.anti-business-model", chapter := .ch 2, section_ := "Mania: September 1998–March 2000",
    text := "The most 'successful' companies embraced an anti-business model: they lost money as they grew.",
    kind := .definition,
    reading := "Profit = users × (lifetime fee − cost to serve − cost to acquire) − fixed cost. Anti-business: a negative margin per user.",
    prop := ∀ N fee cost cac F : ℝ, fee < cost + cac → profitAt (N + 1) fee cost cac F < profitAt N fee cost cac F,
    verdict := .proved antibusiness_loses_more },
  { id := "ch02.irrationality-rational", chapter := .ch 2, section_ := "Mania: September 1998–March 2000",
    text := "Irrationality was rational when adding '.com' to a name could double its value overnight.",
    kind := .argument,
    reading := "Two levels: the market price exceeds fundamental value (irrational), while an individual buyer expects to resell at double (rational for that buyer). A numeric model shows the two can hold together.",
    prop := ∃ p v q : ℝ, v < p ∧ p < q ∧ q = 2 * p,
    verdict := .witnessed irrationality_rational,
    note := "Not a contradiction: 'irrational' describes prices, 'rational' describes individual choices given those prices." },
  { id := "ch02.sanity-eccentric", chapter := .ch 2, section_ := "PayPal Mania",
    text := "In late 1999 everyone seemed ready to believe anything; people flipped companies casually, and acting sanely seemed eccentric.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.paypal-mission", chapter := .ch 2, section_ := "PayPal Mania",
    text := "PayPal aimed to create a new internet currency to replace the U.S. dollar.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.palmpilot-to-email", chapter := .ch 2, section_ := "PayPal Mania",
    text := "PayPal's first product beamed money between PalmPilots and was named one of 1999's worst business ideas; PayPal switched to email payments.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.critical-mass", chapter := .ch 2, section_ := "PayPal Mania",
    text := "PayPal needed a critical mass of at least a million users; advertising cost too much and bank deals fell through.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.signup-bonus", chapter := .ch 2, section_ := "PayPal Mania",
    text := "PayPal paid $10 to each new customer and $10 more for each friend referred.",
    kind := .numeric,
    reading := "With n users of whom k were referred, bonuses = 10n + 10k, so $10–$20 per user. Chapter 11 gives the cost as $20 per customer, which is the figure when every new user came by referral.",
    prop := (∀ n k : ℝ, 0 ≤ k → k ≤ n → 10 * n ≤ bonusTotal n k ∧ bonusTotal n k ≤ 20 * n) ∧
      ∀ n : ℝ, bonusTotal n n = 20 * n,
    verdict := .computed ⟨bonus_bounds, bonus_all_referred⟩,
    note := "The two chapters agree: $10 to the new user plus $10 to the referrer is Chapter 11's $20 per customer. At that rate the million-user target meant about $20 million in bonuses (our arithmetic)." },
  { id := "ch02.exponential-cost", chapter := .ch 2, section_ := "PayPal Mania",
    text := "When you pay people to be customers, exponential growth means an exponentially growing cost structure.",
    kind := .argument,
    reading := "Users grow by a factor r per period; each new user costs b. Then bonus spending also grows by r per period.",
    prop := ∀ (b N0 r : ℝ) (t : ℕ), bonusCost b N0 r (t + 1) = r * bonusCost b N0 r t,
    verdict := .proved cost_grows_exponentially },
  { id := "ch02.path-to-profit", chapter := .ch 2, section_ := "PayPal Mania",
    text := "Given a large user base, PayPal had a clear path to profit by taking a small fee on transactions.",
    kind := .empirical,
    reading := "PayPal's belief about its own economics; recorded as an assumption. It implies a positive margin per user: with lifetime fees above the costs to serve and acquire a user, profit turns positive at scale (positive_margin_profits), while scale with a negative margin does not (small_fee_not_enough).",
    prop := True, verdict := .premise,
    note := "This is PayPal's belief about its own economics, and it implies a positive margin per user. A later chapter reports that fees did exceed acquisition cost; the fair caveat belongs at ch02.paypal-vs-anti-business." },
  { id := "ch02.paypal-vs-anti-business", chapter := .ch 2, section_ := "PayPal Mania",
    text := "PayPal's huge costs were sane, unlike the bubble companies that lost money as they grew.",
    kind := .argument,
    reading := "Profit = users × (lifetime fee − cost to serve − cost to acquire) − fixed cost. With a positive margin per user, profit turns positive beyond some scale; with a negative margin each new user adds to the loss.",
    prop := profitableIfMarginPositive ∧
      (∀ N fee cost cac F : ℝ, fee < cost + cac → profitAt (N + 1) fee cost cac F < profitAt N fee cost cac F),
    verdict := .proved paypal_vs_antibusiness,
    note := "The distinction is real, but here it rests on the margin premise of ch02.path-to-profit, which this chapter asserts rather than shows; a bubble company could have asserted the same. Chapter 11 later reports that PayPal's fees did greatly exceed its acquisition cost." },
  { id := "ch02.raise-before-crash", chapter := .ch 2, section_ := "PayPal Mania",
    text := "PayPal knew the boom would end and raised money quickly while it could.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.wsj-valuation", chapter := .ch 2, section_ := "PayPal Mania",
    text := "After the Wall Street Journal suggested PayPal was worth $500 million, PayPal raised $100 million the next month at that valuation.",
    kind := .numeric,
    reading := "Recorded as an assumption. The book prints no stake or other derived figure, so there is nothing to recompute.",
    prop := True, verdict := .premise,
    note := "Our arithmetic: if $500 million is the value after the money came in, investors got 1/5 of the company; if before, 1/6. The book does not say which." },
  { id := "ch02.korean-wire", chapter := .ch 2, section_ := "PayPal Mania",
    text := "A South Korean firm wired PayPal $5 million without a signed deal and would not say where to return it.",
    kind := .empirical, reading := "An anecdote; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.bought-time", chapter := .ch 2, section_ := "PayPal Mania",
    text := "The March 2000 round bought PayPal the time it needed; the bubble popped just as the deal closed.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.nasdaq", chapter := .ch 2, section_ := "Lessons Learned",
    text := "The Nasdaq peaked at 5,048 in mid-March 2000, fell to 3,321 by mid-April and bottomed at 1,114 in October 2002.",
    kind := .numeric,
    reading := "Recorded as an assumption. The book prints no percentage fall, so there is nothing to recompute.",
    prop := True, verdict := .premise,
    note := "Our arithmetic: a 34% fall in one month and a 78% fall to the bottom. Outside the book, the three figures match the index's closing values on 10 March 2000, 14 April 2000 and 9 October 2002." },
  { id := "ch02.indefinite-future", chapter := .ch 2, section_ := "Lessons Learned",
    text := "After the crash, people treated the future as indefinite and dismissed plans measured in years as extreme.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.bricks-and-brics", chapter := .ch 2, section_ := "Lessons Learned",
    text := "Globalization replaced technology as the hope for the future; investors went back to bricks and BRICs, and real estate became the next bubble.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "Consistent with Chapter 1's claim that most people expect globalization to define the future." },
  { id := "ch02.lesson1-incremental", chapter := .ch 2, section_ := "Lessons Learned",
    text := "Lesson 1, make incremental advances: grand visions inflated the bubble, so they should not be indulged.",
    kind := .normative,
    reading := "The post-crash dogma as the book reports it; recorded as an assumption of the dogma, not of the author. Its 'so', from some grand visions doing harm to every grand vision doing harm, does not follow (lesson1Inference_false).",
    prop := True, verdict := .premise,
    note := "The dogma as Thiel reports it before rejecting it. The jump from one bubble to every grand vision is the dogma's error, and the refutation agrees with the book." },
  { id := "ch02.lesson2-lean", chapter := .ch 2, section_ := "Lessons Learned",
    text := "Lesson 2, stay lean and flexible: 'lean' means unplanned; planning is arrogant, so iterate and experiment.",
    kind := .normative, reading := "Recorded as the dogma's advice; its formal content is lesson2 in ch02.principle2-plan.",
    prop := True, verdict := .premise },
  { id := "ch02.lesson3-competition", chapter := .ch 2, section_ := "Lessons Learned",
    text := "Lesson 3, improve on the competition: the only way to know you have a real business is an existing customer, so improve on products successful competitors already sell.",
    kind := .normative,
    reading := "The post-crash dogma as the book reports it; recorded as an assumption of the dogma. As an argument it is a chain of two conditionals (knowing needs an existing customer; an existing customer means a market with competitors), valid by its form alone, so Lean adds nothing.",
    prop := True, verdict := .premise,
    note := "The weight is in the premises. The step from 'existing customer' to 'a competitor's product' needs the premise that every existing customer already buys from someone." },
  { id := "ch02.lesson4-product", chapter := .ch 2, section_ := "Lessons Learned",
    text := "Lesson 4, focus on product, not sales: bubble-era advertising was wasteful, so the only sustainable growth is viral growth.",
    kind := .normative,
    reading := "The post-crash dogma as the book reports it; recorded as an assumption of the dogma, not of the author. Its 'so', from one wasteful channel (bubble-era ads) to every non-viral channel being unsustainable, does not follow (lesson4Inference_false).",
    prop := True, verdict := .premise,
    note := "The dogma as reported, which the book rejects with 'sales matters just as much as product'. The overreach is the dogma's, not the author's." },
  { id := "ch02.lessons-dogma", chapter := .ch 2, section_ := "Lessons Learned",
    text := "These lessons became dogma; ignoring them is thought to invite the doom of the 2000 crash.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.principle1-boldness", chapter := .ch 2, section_ := "Lessons Learned",
    text := "Opposite principle 1: it is better to risk boldness than triviality.",
    kind := .framework,
    reading := "Lesson 1 splits into a safety claim (only incremental steps are safe) and advice (incremental beats bold). Principle 1: bold beats incremental.",
    prop := (∀ vBold vInc : ℝ, ¬(lesson1Norm vBold vInc ∧ principle1 vBold vInc)) ∧
      (∃ vBold vInc : ℝ, ¬lesson1Norm vBold vInc ∧ ¬principle1 vBold vInc) ∧
      (∃ (safeBold safeInc : Prop) (vBold vInc : ℝ), lesson1Safety safeBold safeInc ∧ principle1 vBold vInc),
    verdict := .proved pair1,
    note := "A contrary of the lesson's advice, not its negation: both fail when the two are equally good. It is compatible with the lesson's safety claim; 'risk boldness' concedes that boldness is unsafe." },
  { id := "ch02.principle2-plan", chapter := .ch 2, section_ := "Lessons Learned",
    text := "Opposite principle 2: a bad plan is better than no plan.",
    kind := .framework,
    reading := "Lesson 2: no plan is at least as good as any plan. Principle 2: a bad plan (plan 0) beats no plan.",
    prop := (∀ (vNo : ℝ) (vPlan : ℕ → ℝ), ¬(lesson2 vNo vPlan ∧ principle2 vNo (vPlan 0))) ∧
      (∃ (vNo : ℝ) (vPlan : ℕ → ℝ), ¬lesson2 vNo vPlan ∧ ¬principle2 vNo (vPlan 0)),
    verdict := .proved pair2,
    note := "Contraries: both fail when a good plan beats no plan but a bad plan does not. The negation of the lesson is only 'some plan beats no plan'." },
  { id := "ch02.principle3-competition", chapter := .ch 2, section_ := "Lessons Learned",
    text := "Opposite principle 3: competitive markets destroy profits.",
    kind := .framework,
    reading := "Lesson 3 is advice (enter a competitive market); principle 3 is a fact about profits. They conflict only with the chapter's opening premise that companies exist to make money.",
    prop := (∀ (profit : Market → ℝ) (choice : Market), ¬(lesson3 choice ∧ principle3 profit ∧ makesMoney profit choice)) ∧
      (∃ (profit : Market → ℝ) (choice : Market), lesson3 choice ∧ principle3 profit) ∧
      (∃ (profit : Market → ℝ) (choice : Market), ¬lesson3 choice ∧ ¬principle3 profit),
    verdict := .proved pair3,
    note := "Without the profit premise the two are compatible; with it they are contraries. The bridge is in the book (ch02.companies-make-money), so the opposition holds." },
  { id := "ch02.competition-destroys-profit", chapter := .ch 2, section_ := "Lessons Learned",
    text := "Competitive markets destroy profits.",
    kind := .argument,
    reading := "Competition = any price above unit cost can be undercut by a rival who still sells above cost. Then the surviving price is at most cost and profit is at most zero.",
    prop := ∀ c p q : ℝ, 0 ≤ q → survives c p → (p - c) * q ≤ 0,
    verdict := .proved competition_destroys_profit,
    note := "Valid for price competition between identical sellers; differentiated products are outside this model." },
  { id := "ch02.principle4-sales", chapter := .ch 2, section_ := "Lessons Learned",
    text := "Opposite principle 4: sales matters just as much as product.",
    kind := .framework,
    reading := "Lesson 4: product weighs more than sales. Principle 4: equal weights.",
    prop := (∀ s p : ℝ, ¬(lesson4 s p ∧ principle4 s p)) ∧ (∃ s p : ℝ, ¬lesson4 s p ∧ ¬principle4 s p),
    verdict := .proved pair4,
    note := "Contraries: both fail if sales matters more than product. The negation of the lesson would be 'sales matters at least as much'." },
  { id := "ch02.not-automatically-true", chapter := .ch 2, section_ := "Lessons Learned",
    text := "We must abandon the post-crash dogmas, but that does not make the opposite ideas automatically true.",
    kind := .argument,
    reading := "Each principle is a contrary of its lesson. Rejecting the four lessons as a set gives only that one of them is false (De Morgan).",
    prop := (¬∀ L1 L2 L3 L4 P1 P2 P3 P4 : Prop, contraries L1 P1 → contraries L2 P2 →
        contraries L3 P3 → contraries L4 P4 → ¬(L1 ∧ L2 ∧ L3 ∧ L4) → (P1 ∧ P2 ∧ P3 ∧ P4)) ∧
      (¬∀ L1 L2 : Prop, ¬(L1 ∧ L2) → ¬L2),
    verdict := .proved not_automatically_true,
    note := "The book's caution is logically right and blocks the De Morgan trap: its claim that the opposites are 'probably more correct' is a separate premise, argued in later chapters, not derived from rejecting the lessons." },
  { id := "ch02.opposite-two-senses", chapter := .ch 2, section_ := "Lessons Learned",
    text := "The chapter opens by finding the contrarian truth behind a delusion and closes by warning that opposite ideas are not automatically true.",
    kind := .argument,
    reading := "'Opposite' in the contrarian schema = negation; the four 'opposite principles' = contraries. The negation of a false belief is true; a contrary need not be.",
    prop := (∀ x y : Prop, (y ↔ ¬x) → ¬x → y) ∧ ¬∀ x y : Prop, ¬(x ∧ y) → ¬x → y,
    verdict := .proved negation_vs_contrary,
    note := "The opening and the closing are consistent because they use 'opposite' in two senses. The four principles are stronger than the negations of the lessons and need their own support." },
  { id := "ch02.bubble-was-real", chapter := .ch 2, section_ := "Lessons Learned",
    text := "There was a bubble: too few startups actually went from 0 to 1, and many only talked about it.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.insanity-and-clarity", chapter := .ch 2, section_ := "Lessons Learned",
    text := "The March 2000 high was a peak of insanity and also a peak of clarity about how much new technology the future would need.",
    kind := .argument,
    reading := "Two dimensions: prices relative to value (insanity) and the forecast of needed technology (clarity). A numeric model shows the two can hold together.",
    prop := ∃ price value need forecast : ℝ, 2 * value < price ∧ forecast = need,
    verdict := .witnessed insanity_and_clarity,
    note := "Not a contradiction: insanity about prices, clarity about needs. The clarity claim also says people judged themselves capable, which the same paragraph says few startups showed." },
  { id := "ch02.need-hubris", chapter := .ch 2, section_ := "Lessons Learned",
    text := "We still need new technology and may need some 1999-style hubris and exuberance to get it.",
    kind := .normative, reading := "Recorded as an assumption. Read with ch02.insanity-and-clarity: the hubris wanted is about the future, not about prices.",
    prop := True, verdict := .premise },
  { id := "ch02.mistaken-reactions", chapter := .ch 2, section_ := "Lessons Learned",
    text := "Ask how much of what you know about business is shaped by mistaken reactions to past mistakes.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch02.think-for-yourself", chapter := .ch 2, section_ := "Lessons Learned",
    text := "The most contrarian thing of all is not to oppose the crowd but to think for yourself.",
    kind := .argument,
    reading := "'Contrarian' in the sense the sentence sets up: forming beliefs independently of the crowd. Thinking for yourself is contrarian in that sense by definition, and a model shows that opposing the crowd is not enough for it: a stance can disagree with the crowd without coming from evidence.",
    prop := (∀ s : Stance, thinksForSelf s → contrarianIndependent s) ∧
      (∃ s : Stance, contrarianOpposes s ∧ ¬contrarianIndependent s),
    verdict := .witnessed thinking_for_self_repaired,
    note := "The redefinition is stated openly, not hidden: independent judgment is the rarest stance. That fits Chapter 1, whose question asks what independent thinking produces that few others share." },
  { id := "ch02.consistent", chapter := .ch 2, section_ := "Lessons Learned",
    text := "The chapter's premises can all hold together.",
    kind := .argument,
    reading := "One model: 90% hold a false belief, 5% its negation (ε = 10%); price 2 against value 1 and resale 4; PayPal fee 20 against costs 12 with growth ×2; competitive price at cost; bold 1 against incremental 0; no plan 0, bad plan 1, good plan 2; competitive profit 0, new-market profit 1; sales and product weighted equally.",
    prop := ∃ m : Model, premises m,
    verdict := .witnessed premises_consistent }
]

end ZeroToLean.Ch02
