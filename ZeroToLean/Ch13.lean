import Mathlib
import ZeroToLean.Core

/-!
# Chapter 13: Seeing Green

Concepts: the seven questions every business must answer, read as a scorecard; cleantech's
failures question by question (engineering, timing, monopoly, people, distribution,
durability, secret); the myth of social entrepreneurship; Tesla as the 7-for-7 case; and
Energy 2.0, where the advice is to think small.

The checks that matter most: the scorecard's own wording (one mistake dooms you, yet five or
six right answers might work), how the chapter supports "nail all seven and you succeed"
(one survivor, chosen after the fact), the solar-efficiency comparison with
microprocessors, and the suit rule's record.
-/

namespace ZeroToLean.Ch13

/-! ## The seven questions as a scorecard -/

/-- The seven questions. -/
inductive Question
  | engineering | timing | monopoly | people | distribution | durability | secret
  deriving DecidableEq, Repr

def allQuestions : List Question :=
  [.engineering, .timing, .monopoly, .people, .distribution, .durability, .secret]

theorem seven_questions :
    allQuestions.length = 7 ∧ allQuestions.Nodup ∧ ∀ q : Question, q ∈ allQuestions := by
  refine ⟨rfl, by decide, fun q => ?_⟩
  cases q <;> simp [allQuestions]

/-- A company as the chapter scores it. -/
structure Company where
  /-- Which of the seven questions it answered well. -/
  good : Question → Bool
  succeeds : Bool
  great : Bool := false
  /-- Its founders wore suits to pitch meetings. -/
  suit : Bool := false
  /-- It took government money or a government loan. -/
  govBacked : Bool := false

/-- Number of good answers, 0 to 7. -/
def score (c : Company) : ℕ := (allQuestions.filter c.good).length

/-- "If you nail all seven, you'll master fortune and succeed." -/
def nailAllSucceeds (cs : List Company) : Prop := ∀ c ∈ cs, score c = 7 → c.succeeds = true

/-- Literal reading of "any one of those mistakes is enough to doom your company". -/
def anyMistakeDooms (cs : List Company) : Prop := ∀ c ∈ cs, score c < 7 → c.succeeds = false

/-- Charitable reading: a single mistake *can* doom a company. -/
def oneMistakeCanDoom (cs : List Company) : Prop := ∃ c ∈ cs, score c = 6 ∧ c.succeeds = false

/-- "Even getting five or six correct might work." -/
def fiveOrSixMightWork (cs : List Company) : Prop :=
  ∃ c ∈ cs, (score c = 5 ∨ score c = 6) ∧ c.succeeds = true

/-- "Any great business plan must address every one of them." -/
def greatNeedsAll (cs : List Company) : Prop := ∀ c ∈ cs, c.great = true → score c = 7

/-- "If you don't have good answers to these questions ... your business will fail." -/
def noAnswersFail (cs : List Company) : Prop := ∀ c ∈ cs, score c = 0 → c.succeeds = false

/-- More than half the companies failed. -/
def mostFail (cs : List Company) : Prop :=
  cs.length < 2 * (cs.filter fun c => !c.succeeds).length

def allGood : Question → Bool := fun _ => true
def allBad : Question → Bool := fun _ => false
def missing (qs : List Question) : Question → Bool := fun q => !(qs.contains q)

/-! The companies the chapter discusses, scored for the model. The scores of the failures are
model inputs, chosen to match the chapter's diagnosis; nothing below depends on their exact
values except that they are below seven. -/

def tesla : Company := { good := allGood, succeeds := true, great := true, govBacked := true }
def solyndra : Company := { good := allBad, succeeds := false, suit := true, govBacked := true }
def betterPlace : Company :=
  { good := missing [.distribution, .monopoly, .durability], succeeds := false, suit := true }
def miaSole : Company :=
  { good := missing [.monopoly, .secret, .durability], succeeds := false, suit := true }
def evergreen : Company :=
  { good := missing [.durability, .secret, .engineering], succeeds := false, suit := true }
/-- Hypothetical: six good answers and it worked ("might work"). -/
def sixAndLucky : Company := { good := missing [.timing], succeeds := true }
/-- Hypothetical: six good answers and the one miss was fatal. -/
def sixAndDoomed : Company := { good := missing [.durability], succeeds := false }
/-- Hypothetical: seven good answers and still failed. The chapter never looks for one. -/
def sevenAndUnlucky : Company := { good := allGood, succeeds := false }

/-- The cases the chapter actually examines. -/
def observed : List Company := [tesla, solyndra, betterPlace, miaSole, evergreen]

/-- The model used for the chapter's consistency check. -/
def bookWorld : List Company := observed ++ [sixAndLucky, sixAndDoomed]

/-- The literal scorecard contradicts itself: no population has "any miss dooms" and "a
five- or six-answer company worked". -/
theorem dooms_vs_mightWork : ¬∃ cs, anyMistakeDooms cs ∧ fiveOrSixMightWork cs := by
  rintro ⟨cs, hd, c, hc, h56, hs⟩
  have h7 : score c < 7 := by omega
  have := hd c hc h7
  rw [this] at hs
  exact Bool.false_ne_true hs

/-- The charitable scorecard is consistent: seven suffices, great needs seven, zero fails,
one miss can doom, and five or six can still work. -/
def scorecardCharitable : Prop :=
  ∃ cs, nailAllSucceeds cs ∧ fiveOrSixMightWork cs ∧ oneMistakeCanDoom cs ∧ greatNeedsAll cs ∧
    noAnswersFail cs

theorem scorecard_reconciled : scorecardCharitable := by
  refine ⟨bookWorld, ?_, ⟨sixAndLucky, by simp [bookWorld], by decide⟩,
    ⟨sixAndDoomed, by simp [bookWorld], by decide⟩, ?_, ?_⟩
  · unfold nailAllSucceeds; decide
  · unfold greatNeedsAll; decide
  · unfold noAnswersFail; decide

/-! ### Overdetermined failure

"It's hard to know exactly why any particular cleantech company failed, since almost all of
them made several serious mistakes." With several fatal mistakes, the company failed because
of neglect, but fixing any single mistake would not have saved it. -/

def overdetermined (fatal : Question → Bool) (c : Company) : Prop :=
  (∃ q, fatal q = true ∧ c.good q = false) ∧
  ∀ q, ∃ q', q' ≠ q ∧ fatal q' = true ∧ c.good q' = false

theorem hard_to_know_why : ∃ (fatal : Question → Bool) (c : Company), overdetermined fatal c :=
  ⟨allGood, solyndra, ⟨.engineering, rfl, rfl⟩, fun q => by
    cases q
    · exact ⟨.timing, by decide, rfl, rfl⟩
    all_goals exact ⟨.engineering, by decide, rfl, rfl⟩⟩

/-! ### Government did not doom cleantech by itself -/

def govPoisons (cs : List Company) : Prop := ∀ c ∈ cs, c.govBacked = true → c.succeeds = false

theorem not_just_government : ∀ cs, tesla ∈ cs → ¬govPoisons cs :=
  fun _ ht h => absurd (h tesla ht rfl) (by decide)

def inherentlyDoomed (cs : List Company) : Prop := ∀ c ∈ cs, c.succeeds = false

theorem nothing_inherently_wrong : ∀ cs, tesla ∈ cs → ¬inherentlyDoomed cs :=
  fun _ ht h => absurd (h tesla ht) (by decide)

/-! ### Tesla as evidence: one survivor -/

/-- As read: the cases the chapter examines establish "seven good answers → success" for any
population that contains them. -/
def casesEstablishSufficiency : Prop :=
  ∀ cs : List Company, (∀ c ∈ observed, c ∈ cs) → nailAllSucceeds cs

theorem survivorship_refuted : ¬casesEstablishSufficiency := by
  intro h
  have := h (observed ++ [sevenAndUnlucky]) (fun c hc => List.mem_append_left _ hc)
    sevenAndUnlucky (by simp) (by decide)
  exact Bool.false_ne_true this

/-- Repair: the rule holds on the examined cases, and it holds in general if no company with
seven good answers lies outside them. -/
def sufficiencyIfNoHiddenSevens : Prop :=
  nailAllSucceeds observed ∧
  ∀ cs : List Company, (∀ c ∈ cs, score c = 7 → c ∈ observed) → nailAllSucceeds cs

theorem sufficiency_repaired : sufficiencyIfNoHiddenSevens := by
  have hobs : nailAllSucceeds observed := by unfold nailAllSucceeds; decide
  exact ⟨hobs, fun cs hcs c hc h7 => hobs c (hcs c hc h7) h7⟩

/-! ## The Engineering Question -/

/-- Per unit of cell area, a cylinder of radius `r` and length `L` in a perpendicular beam
catches `2rL` of light over `2πrL` of surface; a flat cell facing the sun catches its full area. -/
theorem cylinder_ratio (r L : ℝ) (hr : 0 < r) (hL : 0 < L) :
    (2 * r * L) / (2 * Real.pi * r * L) = 1 / Real.pi := by
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [div_eq_div_iff (by positivity) hp]
  ring

/-- Even if mirrors lit the underside as fully as the top, the cylinder would reach only `2/π`
of a flat cell. -/
theorem mirrors_fall_short (r L : ℝ) (hr : 0 < r) (hL : 0 < L) :
    (2 * (2 * r * L)) / (2 * Real.pi * r * L) < 1 := by
  rw [div_lt_one (by positivity)]
  have h3 := Real.pi_gt_three
  nlinarith [mul_pos (sub_pos.mpr (by linarith : (2 : ℝ) < Real.pi)) (mul_pos hr hL)]

/-- Net value to a customer of switching: improvement factor `k` against the extra cost and
risk `c` of a new product, both as ratios to the old product. -/
def netGain (k c : ℝ) : ℝ := k - (1 + c)

theorem incremental_can_vanish :
    (∃ c : ℝ, 0 ≤ c ∧ netGain 1.2 c ≤ 0) ∧ ∀ c : ℝ, c < 9 → 0 < netGain 10 c :=
  ⟨⟨0.2, by norm_num, by norm_num [netGain]⟩, fun c hc => by unfold netGain; linarith⟩

/-! ## The Timing Question -/

/-- As read: solar efficiency could have followed computing's exponential path (doubling every
two years from Bell Labs' 6%) without passing 100%. -/
def efficiencyCouldDouble : Prop :=
  ∃ e : ℕ → ℝ, e 0 = 0.06 ∧ (∀ n, e (n + 1) = 2 * e n) ∧ ∀ n, e n ≤ 1

theorem efficiency_cannot_double : ¬efficiencyCouldDouble := by
  rintro ⟨e, h0, hd, hb⟩
  have h1 := hd 0
  have h2 := hd 1
  have h3 := hd 2
  have h4 := hd 3
  have h5 := hd 4
  norm_num at h1 h2 h3 h4 h5
  have he : e 5 = 32 * e 0 := by rw [h5, h4, h3, h2, h1]; ring
  have := hb 5
  rw [he, h0] at this
  norm_num at this

/-- Repair: judged in absolute terms the pace was slow: under 0.36 points a year, and about a
fourfold gain in 54 years. -/
def efficiencySlowInPoints : Prop :=
  ((25 : ℚ) - 6) / (2008 - 1954) < 0.36 ∧ (25 : ℚ) / 6 < 5

theorem efficiency_slow : efficiencySlowInPoints := by unfold efficiencySlowInPoints; norm_num

/-! ## The Monopoly Question -/

/-- A fixed capacity is a smaller share of a wider market. -/
theorem share_shrinks (s M M' : ℝ) (hs : 0 < s) (hM : 0 < M) (h : M < M') : s / M' < s / M :=
  div_lt_div_of_pos_left hs hM h

/-- Taking a share from a small market and applying it to a big one overstates what you own. -/
theorem mixed_market_overstates (s Ms Ml : ℝ) (hs : 0 < s) (hMs : 0 < Ms) (h : Ms < Ml) :
    s < s / Ms * Ml := by
  rw [div_mul_eq_mul_div, lt_div_iff₀ hMs]
  nlinarith

/-- If more than a dozen kinds of cell split the market evenly, even all of thin film is under
8% of solar. -/
theorem thin_film_ceiling (s : ℝ) (_h0 : 0 ≤ s) (h1 : s ≤ 1) : s * (1 / 13) < 0.08 := by
  linarith

/-! ## The People Question -/

structure Exec where
  technologist : Bool
  suit : Bool
  looksLikeSalesman : Bool
  goodAtSales : Bool

/-- "Real technologists wear T-shirts and jeans." -/
def realTechNoSuit (es : List Exec) : Prop := ∀ e ∈ es, e.technologist = true → e.suit = false

/-- "The best sales is hidden." -/
def bestSalesHidden (es : List Exec) : Prop :=
  ∀ e ∈ es, e.goodAtSales = true → e.looksLikeSalesman = false

def musk : Exec := ⟨true, false, false, true⟩
def harrison : Exec := ⟨false, true, true, false⟩
def bookExecs : List Exec := [musk, harrison]

/-- Musk sells superbly and does not look like a salesman: the People section's rules hold. -/
theorem musk_reconciled :
    realTechNoSuit bookExecs ∧ bestSalesHidden bookExecs ∧
      musk.goodAtSales = true ∧ musk.technologist = true :=
  ⟨by unfold realTechNoSuit; decide, by unfold bestSalesHidden; decide, rfl, rfl⟩

/-- A screen: `true` means invest. -/
def suitScreen (c : Company) : Bool := !c.suit

def avoidsFailures (screen : Company → Bool) (cs : List Company) : Prop :=
  ∀ c ∈ cs, c.succeeds = false → screen c = false

def backsASuccess (screen : Company → Bool) (cs : List Company) : Prop :=
  ∃ c ∈ cs, c.succeeds = true ∧ screen c = true

/-- As read: a screen that kept you out of every failure has thereby shown it can pick
winners (beats passing on everything). -/
def avoidingShowsSkill : Prop :=
  ∀ cs, avoidsFailures suitScreen cs → backsASuccess suitScreen cs

theorem avoiding_not_skill : ¬avoidingShowsSkill := by
  intro h
  obtain ⟨c, hc, hs, _⟩ := h [solyndra] (by unfold avoidsFailures; decide)
  simp at hc
  subst hc
  exact Bool.false_ne_true hs

/-- Repair: on the chapter's own cases, including Tesla, the screen avoids every failure and
backs the one success. -/
def screenOnBookCases : Prop := avoidsFailures suitScreen observed ∧ backsASuccess suitScreen observed

theorem screen_on_book_cases : screenOnBookCases :=
  ⟨by unfold avoidsFailures; decide, ⟨tesla, by simp [observed], rfl, rfl⟩⟩

/-! ## The Secret Question and Energy 2.0 -/

/-- Profit of each of `n` undifferentiated firms that split demand `M` at price `p` and unit
cost `c`. -/
noncomputable def eachProfit (M p c : ℝ) (n : ℕ) : ℝ := (p - c) * (M / n)

/-- A huge need does not make an opportunity for all comers: with identical products, price
falls to cost and no firm profits, whatever the size of the market. -/
theorem need_not_opportunity :
    ¬∀ (M c : ℝ) (n : ℕ), 0 < M → 0 < n → 0 < eachProfit M c c n := by
  intro h
  have := h 1 1 1 one_pos one_pos
  simp [eachProfit] at this

/-- If the world's resources fall short of giving everyone a level `u`, no way of dividing them
gives everyone `u`. -/
theorem redistribution_cannot (N : ℕ) (x : Fin N → ℝ) (u : ℝ) (h : ∑ i, x i < N * u) :
    ∃ i, x i < u := by
  by_contra hc
  simp only [not_exists, not_lt] at hc
  have hs : ∑ _i : Fin N, u ≤ ∑ i, x i := Finset.sum_le_sum fun i _ => hc i
  simp at hs
  linarith

/-! ## Tesla: 7 for 7 -/

/-- A top rating does not by itself mean an order of magnitude better than the runner-up. -/
theorem top_rank_not_ten_x :
    ¬∀ (rivals : List ℝ) (t : ℝ), (∀ s ∈ rivals, s < t) → ∀ s ∈ rivals, 10 * s ≤ t := by
  intro h
  have := h [98] 99 (by norm_num) 98 (by simp)
  norm_num at this

/-- Own stores: higher fixed cost, lower cost per car. Past some volume they are cheaper. -/
theorem own_stores_pay_off (FT FD mT mD : ℝ) (hm : mT < mD) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → FT + mT * n < FD + mD * n := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((FT - FD) / (mD - mT))
  refine ⟨N, fun n hn => ?_⟩
  have hpos : 0 < mD - mT := by linarith
  have h1 : (FT - FD) / (mD - mT) < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
  rw [div_lt_iff₀ hpos] at h1
  nlinarith

/-- A head start plus a faster pace: the lead grows over time. -/
theorem lead_widens (a b va vb : ℝ) (hv : vb < va) :
    StrictMono fun t : ℝ => (a + va * t) - (b + vb * t) := by
  intro s t hst
  show (a + va * s) - (b + vb * s) < (a + va * t) - (b + vb * t)
  nlinarith

/-! ## Social entrepreneurship -/

structure Project where
  goodForSociety : Bool
  seenAsGood : Bool

/-- "Socially good" has two senses, and they come apart both ways. -/
theorem social_ambiguity : ∃ p q : Project,
    p.seenAsGood = true ∧ p.goodForSociety = false ∧ q.goodForSociety = true ∧ q.seenAsGood = false :=
  ⟨⟨false, true⟩, ⟨true, false⟩, rfl, rfl, rfl, rfl⟩

/-! ## Consistency of the chapter's premises -/

def ch13Premises (cs : List Company) (es : List Exec) (people : ℕ) (total u : ℝ) : Prop :=
  nailAllSucceeds cs ∧ fiveOrSixMightWork cs ∧ oneMistakeCanDoom cs ∧ greatNeedsAll cs ∧
  noAnswersFail cs ∧ mostFail cs ∧ (∀ c ∈ observed, c ∈ cs) ∧
  (∀ c ∈ cs, c.suit = true → c.succeeds = false) ∧
  realTechNoSuit es ∧ bestSalesHidden es ∧ musk ∈ es ∧
  0 < people ∧ total < people * u

theorem ch13_consistent : ∃ cs es people total u, ch13Premises cs es people total u := by
  refine ⟨bookWorld, bookExecs, 2, 1, 1, ?_⟩
  unfold ch13Premises
  refine ⟨?_, ⟨sixAndLucky, by simp [bookWorld], by decide⟩,
    ⟨sixAndDoomed, by simp [bookWorld], by decide⟩, ?_, ?_, ?_,
    fun c hc => List.mem_append_left _ hc, ?_, ?_, ?_, by simp [bookExecs], by norm_num,
    by norm_num⟩
  · unfold nailAllSucceeds; decide
  · unfold greatNeedsAll; decide
  · unfold noAnswersFail; decide
  · unfold mostFail; decide
  · decide
  · unfold realTechNoSuit; decide
  · unfold bestSalesHidden; decide

/-! ## The ledger -/

open ZeroToLean in
def ledger : List Claim := [
  -- Seeing Green (opening)
  { id := "ch13.cleantech-consensus", chapter := .ch 13, section_ := "Seeing Green",
    text := "Around 2000 everyone agreed clean technology was the next big thing: smog in Beijing, arsenic in Bangladesh's wells, hurricanes read as signs of warming, and Al Gore's call to act as if mobilizing for war.",
    kind := .empirical, reading := "Historical description; recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "The universal agreement matters later: the Secret Question section treats it as the sign that the idea was conventional." },
  { id := "ch13.investment-figures", chapter := .ch 13, section_ := "Seeing Green",
    text := "Entrepreneurs started thousands of cleantech companies and investors put more than $50 billion into them.",
    kind := .numeric, reading := "Printed figures with nothing in the text to recompute them against.",
    prop := True, verdict := .premise },
  { id := "ch13.bubble", chapter := .ch 13, section_ := "Seeing Green",
    text := "It did not work: the result was a cleantech bubble. Solyndra is the best-known failure, and more than 40 solar manufacturers closed or went bankrupt in 2012 alone.",
    kind := .empirical, reading := "Historical claim; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch13.not-just-government", chapter := .ch 13, section_ := "Seeing Green",
    text := "Conservatives say green energy was poisoned once government made it a priority; the truth is more complex than government failure.",
    kind := .argument,
    reading := "The conservative view read as a rule: every government-backed cleantech company fails. Tesla, which took a $465 million Department of Energy loan and thrived, is in the population.",
    prop := ∀ cs, tesla ∈ cs → ¬govPoisons cs,
    verdict := .proved not_just_government,
    note := "The chapter's own Tesla case refutes the simple government-failure rule, so the book's rejection of it is sound." },
  { id := "ch13.energy-priority", chapter := .ch 13, section_ := "Seeing Green",
    text := "There were, and still are, good reasons to make energy a priority.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch13.crashed-because", chapter := .ch 13, section_ := "Seeing Green",
    text := "Most cleantech companies failed because they ignored at least one of seven questions that any business has to answer.",
    kind := .empirical,
    reading := "A causal claim about the whole population. How the chapter supports the scorecard is checked in ch13.tesla-instructive.",
    prop := True, verdict := .premise },
  { id := "ch13.seven-questions", chapter := .ch 13, section_ := "Seeing Green",
    text := "The seven questions: engineering, timing, monopoly, people, distribution, durability and secret.",
    kind := .framework,
    reading := "Recorded as a framework: seven distinct questions on which every company is scored.",
    prop := True, verdict := .premise },
  { id := "ch13.great-needs-all", chapter := .ch 13, section_ := "Seeing Green",
    text := "In any industry, a great business plan has to deal with all seven questions.",
    kind := .normative,
    reading := "A necessary condition: a great company has seven good answers. 'Address' is read as 'answer well'. Stated here on bookWorld, the model used in ch13.consistent; assumed of real companies.",
    prop := greatNeedsAll bookWorld, verdict := .premise },
  { id := "ch13.bad-answers-fail", chapter := .ch 13, section_ := "Seeing Green",
    text := "Companies without good answers run into 'bad luck' and fail; cleantech founders launched companies with no good answers at all, which amounted to waiting for a miracle.",
    kind := .empirical,
    reading := "Read as: a company with no good answers fails. Stated on bookWorld; assumed of real companies.",
    prop := noAnswersFail bookWorld, verdict := .premise },
  { id := "ch13.nail-all-seven", chapter := .ch 13, section_ := "Seeing Green",
    text := "If you nail all seven, you'll master fortune and succeed.",
    kind := .empirical,
    reading := "A sufficient condition: every company with seven good answers succeeds. Stated on bookWorld; assumed of real companies.",
    prop := nailAllSucceeds bookWorld, verdict := .premise },
  { id := "ch13.one-mistake-vs-five-or-six", chapter := .ch 13, section_ := "Seeing Green",
    text := "Getting five or six of the seven right might work; yet any one of the mistakes is enough to doom your company.",
    kind := .argument,
    reading := "Literal: every company with fewer than seven good answers fails, and some company with five or six good answers succeeds. Charitable: one mistake can doom a company (some one-miss company fails), alongside the other scorecard rules.",
    prop := ∃ cs, anyMistakeDooms cs ∧ fiveOrSixMightWork cs,
    verdict := .repaired scorecardCharitable dooms_vs_mightWork scorecard_reconciled,
    flaw := some .contradiction,
    note := "Read literally, the two sentences cannot both hold: a company with six good answers has made one mistake, so it is doomed and cannot 'work'. Read 'is enough to doom' as 'can doom', and the whole scorecard is consistent: seven suffices, a great company needs seven, zero fails, and the middle is uncertain." },
  { id := "ch13.hard-to-know-why", chapter := .ch 13, section_ := "Seeing Green",
    text := "It is hard to know why any one cleantech company failed, since almost all made several serious mistakes.",
    kind := .argument,
    reading := "Each fatal bad answer is enough for failure. A company with two or more is overdetermined: it failed through neglect, but fixing any one mistake leaves another. Such a company is exhibited.",
    prop := ∃ (fatal : Question → Bool) (c : Company), overdetermined fatal c,
    verdict := .witnessed hard_to_know_why,
    note := "Consistent with 'crashed because they neglected the questions': the cause is the neglect as a whole, and no single mistake is the one cause." },
  -- The Engineering Question
  { id := "ch13.ten-x-bar", chapter := .ch 13, section_ := "The Engineering Question",
    text := "A great tech company needs proprietary technology ten times better than the closest substitute; cleantech rarely reached 2x, let alone 10x, and some products were worse.",
    kind := .normative, reading := "The 10x standard from Chapter 5, recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch13.cylinder-one-over-pi", chapter := .ch 13, section_ := "The Engineering Question",
    text := "Roughly speaking, Solyndra's tube-shaped cells were only 1/π as efficient as flat cells, because less direct sunlight hits them.",
    kind := .numeric,
    reading := "First approximation: one direct beam, light caught per unit of cell area. A cylinder of radius r and length L catches 2rL over a surface of 2πrL; a flat cell facing the sun catches its whole area. Diffuse light and panel spacing are ignored.",
    prop := ∀ r L : ℝ, 0 < r → 0 < L → (2 * r * L) / (2 * Real.pi * r * L) = 1 / Real.pi,
    verdict := .computed cylinder_ratio,
    note := "The figure is exact under this reading, about 0.32. It compares cells per unit of cell area, not per unit of roof." },
  { id := "ch13.mirrors-cannot-recover", chapter := .ch 13, section_ := "The Engineering Question",
    text := "Solyndra used mirrors to light the undersides of its cells, but it is hard to recover from a radically inferior start.",
    kind := .argument,
    reading := "Best case for the mirrors: the underside is lit as brightly as the top, doubling the light caught.",
    prop := ∀ r L : ℝ, 0 < r → 0 < L → (2 * (2 * r * L)) / (2 * Real.pi * r * L) < 1,
    verdict := .proved mirrors_fall_short,
    note := "Even perfect mirrors give 2/π, about 0.64, of a flat cell per unit of cell area." },
  { id := "ch13.incremental-no-improvement", chapter := .ch 13, section_ := "The Engineering Question",
    text := "Incremental gains often mean no gain for the user: a turbine 20% better in the lab may not cover the costs and risks of any new product.",
    kind := .argument,
    reading := "Customer value of switching = improvement factor minus (1 + extra cost and risk). Both as ratios to the old product. A cost and risk is exhibited that wipes out a 20% gain; a 10x gain survives any below 900%.",
    prop := (∃ c : ℝ, 0 ≤ c ∧ netGain 1.2 c ≤ 0) ∧ ∀ c : ℝ, c < 9 → 0 < netGain 10 c,
    verdict := .witnessed incremental_can_vanish,
    note := "A 20% gain is wiped out by 20% of extra cost and risk; a 10x gain survives anything under 900%." },
  { id := "ch13.transparent-superiority", chapter := .ch 13, section_ := "The Engineering Question",
    text := "Even a real 20% net gain meets skepticism, because buyers are used to exaggerated claims; only a 10x product offers transparent superiority.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "The argument supports a margin far above 20%, not the number 10 itself; the book uses 10x as a rule of thumb." },
  -- The Timing Question
  { id := "ch13.microprocessor-analogy", chapter := .ch 13, section_ := "The Timing Question",
    text := "In 2008 SpectraWatt's CEO likened solar to microprocessors in the late 1970s; the need for improvement was real, but the analogy was off, since computing grew exponentially from 1970.",
    kind := .empirical, reading := "Historical claim; recorded as an assumption. The argument against the analogy is ch13.efficiency-linear.",
    prop := True, verdict := .premise },
  { id := "ch13.half-century", chapter := .ch 13, section_ := "The Timing Question",
    text := "The first silicon solar cell (Bell Labs, 1954) came more than half a century before the 2008 press release.",
    kind := .numeric, reading := "Years between 1954 and 2008.",
    prop := (50 : ℕ) < 2008 - 1954, verdict := .computed (by decide) },
  { id := "ch13.efficiency-linear", chapter := .ch 13, section_ := "The Timing Question",
    text := "Photovoltaic efficiency improved slowly and linearly, from about 6% in Bell's first cell to under 25% in the field today, unlike computing's exponential growth.",
    kind := .argument,
    reading := "The contrast is read as a test solar could have passed: a microprocessor-like path in efficiency, doubling every two years from 6%, while staying at or below 100%.",
    prop := efficiencyCouldDouble,
    verdict := .repaired efficiencySlowInPoints efficiency_cannot_double efficiency_slow,
    flaw := some .unitMismatch,
    note := "Efficiency is capped at 100%, so it cannot grow exponentially for long: from 6%, five doublings pass 100%. Comparing its shape with transistor counts, which have no cap, shows nothing. The absolute pace (under 0.36 points a year, about fourfold in 54 years) is slow and supports the conclusion on its own." },
  { id := "ch13.slow-market-plan", chapter := .ch 13, section_ := "The Timing Question",
    text := "A slow-moving market can be worth entering, but only with a definite, realistic plan to take it over; the failed cleantech companies had none.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  -- The Monopoly Question
  { id := "ch13.big-markets-competitive", chapter := .ch 13, section_ := "The Monopoly Question",
    text := "Doerr pitched energy as a trillion-dollar market; huge markets mean ruthless competition, so a trillion-dollar market is not good news.",
    kind := .empirical, reading := "The competition thesis of Chapter 3, recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch13.miasole-thin-film", chapter := .ch 13, section_ := "The Monopoly Question",
    text := "Leading thin-film might not have helped MiaSolé, since thin film is just one of more than a dozen kinds of solar cell.",
    kind := .argument,
    reading := "'More than a dozen' read as at least 13. The argument needs the kinds to be of similar size; with 13 equal kinds, owning all of thin film is a 1/13 share.",
    prop := ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s * (1 / 13) < 0.08,
    verdict := .proved thin_film_ceiling,
    note := "Valid only with the similar-size assumption: if thin film were most of the market, leading it would matter. The book hedges with 'might', so no flaw is recorded." },
  { id := "ch13.miasole-outcome", chapter := .ch 13, section_ := "The Monopoly Question",
    text := "MiaSolé's CEO called it one of several very strong thin-film startups, then predicted it would be the world's largest thin-film maker within a year; it was sold in 2013 for hundreds of millions less than investors had put in.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch13.share-solar", chapter := .ch 13, section_ := "The Monopoly Question",
    text := "100 MW of installed capacity is 10.53% of U.S. solar (950 MW) but less than 1% of global solar (18 GW).",
    kind := .numeric, reading := "Share = 100 / market size, in megawatts, as a percentage; 10.53 read to two decimals.",
    prop := (10.525 : ℚ) ≤ 100 / 950 * 100 ∧ (100 : ℚ) / 950 * 100 < 10.535 ∧ (100 : ℚ) / 18000 * 100 < 1,
    verdict := .computed (by norm_num) },
  { id := "ch13.share-energy", chapter := .ch 13, section_ := "The Monopoly Question",
    text := "Against 420 GW of renewables the same 100 MW is 0.02%, and against 15,000 GW of all power capacity it is a drop in the ocean.",
    kind := .numeric, reading := "0.02% read as rounded to two decimals of a percent; 'a drop in the ocean' read as under 0.001%.",
    prop := (0.015 : ℚ) ≤ 100 / 420000 * 100 ∧ (100 : ℚ) / 420000 * 100 < 0.025 ∧ (100 : ℚ) / 15000000 * 100 < 0.001,
    verdict := .computed (by norm_num),
    note := "The exact values are 0.0238% and 0.00067%." },
  { id := "ch13.share-shrinks", chapter := .ch 13, section_ := "The Monopoly Question",
    text := "Each wider definition of the market shrinks the same company's share.",
    kind := .argument,
    reading := "The four markets nest (950 MW < 18 GW < 420 GW < 15,000 GW), and a fixed capacity is a smaller share of a larger market.",
    prop := ((950 : ℚ) < 18000 ∧ (18000 : ℚ) < 420000 ∧ (420000 : ℚ) < 15000000) ∧
      ∀ s M M' : ℝ, 0 < s → 0 < M → M < M' → s / M' < s / M,
    verdict := .proved ⟨by norm_num, share_shrinks⟩ },
  { id := "ch13.shrink-then-inflate", chapter := .ch 13, section_ := "The Monopoly Question",
    text := "Cleantech founders shrank their market to look differentiated, then asked to be valued on huge markets; you cannot dominate a fictional submarket, and huge markets are highly competitive.",
    kind := .argument,
    reading := "The founders' move: take the share from the small market and apply it to the big one. With the chapter's numbers, 10.53% of 15,000 GW is about 15,800 times the 100 MW actually owned.",
    prop := (∀ s Ms Ml : ℝ, 0 < s → 0 < Ms → Ms < Ml → s < s / Ms * Ml) ∧
      (15000 : ℚ) < 100 / 950 * 15000000 / 100,
    verdict := .proved ⟨mixed_market_overstates, by norm_num⟩,
    note := "The book correctly identifies an equivocation on 'the market' by the founders it describes; the flaw is theirs, not the book's." },
  { id := "ch13.british-restaurant", chapter := .ch 13, section_ := "The Monopoly Question",
    text := "A new British restaurant in downtown Palo Alto would have been a better bet for most cleantech founders.",
    kind := .argument,
    reading := "Chapter 3 uses the British restaurant as a bad business. 'Better off' is comparative: a bad business can still beat a worse one. Returns are exhibited where both lose and the restaurant loses less.",
    prop := ∃ restaurant cleantech : ℝ, restaurant < 0 ∧ cleantech < restaurant,
    verdict := .witnessed ⟨-1, -2, by norm_num, by norm_num⟩,
    note := "No conflict with Chapter 3: the joke ranks two losing businesses." },
  -- The People Question
  { id := "ch13.nontechnical-teams", chapter := .ch 13, section_ := "The People Question",
    text := "Energy problems are engineering problems, yet the cleantech companies that failed were run by nontechnical salesman-executives, good at raising money and subsidies, less good at products.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch13.suit-signal", chapter := .ch 13, section_ := "The People Question",
    text := "Cleantech executives wore suits and ties, a red flag because real technologists wear T-shirts and jeans.",
    kind := .argument,
    reading := "Recorded as an assumption: no real technologist wears a suit to a pitch. 'A founder in a suit is not a technologist' is the same statement turned around, so the claim rests on the premise.",
    prop := True, verdict := .premise,
    note := "The word 'real' lets a technologist in a suit be ruled not real." },
  { id := "ch13.suit-rule-record", chapter := .ch 13, section_ := "The People Question",
    text := "Founders Fund passed on any company whose founders dressed up for pitches; checking the technology might have avoided the same bad investments, but the suit rule got to the truth faster.",
    kind := .argument,
    reading := "As read: a screen that kept the fund out of every failure has shown it can pick winners, that is, it beats passing on every company.",
    prop := avoidingShowsSkill,
    verdict := .repaired screenOnBookCases avoiding_not_skill screen_on_book_cases,
    flaw := some .hastyGeneralization, minor := true,
    note := "In a sector where nearly everything failed, any rule that passes on most companies avoids the failures, so the record says little about the suit rule. Extending it to every tech CEO rests on the book's stated reasons and one bubble, not on a tested record." },
  { id := "ch13.best-sales-hidden", chapter := .ch 13, section_ := "The People Question",
    text := "Good selling is invisible, so a CEO who looks like a salesman is probably poor at sales and poorer at technology.",
    kind := .argument,
    reading := "Recorded as an assumption: anyone good at sales does not look like a salesman. 'Who looks like a salesman is bad at sales' is the same statement turned around (the 'probably' dropped), so the claim rests on the premise.",
    prop := True, verdict := .premise },
  -- The Distribution Question
  { id := "ch13.distribution-matters", chapter := .ch 13, section_ := "The Distribution Question",
    text := "Cleantech companies courted governments and investors but forgot customers; getting a product sold and delivered matters at least as much as the product.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch13.better-place-figures", chapter := .ch 13, section_ := "The Distribution Question",
    text := "Better Place raised and spent more than $800 million from 2007 to 2012, sold about 1,000 cars, and its assets sold for $12 million in 2013.",
    kind := .numeric,
    reading := "Spending per car sold, and the share of the spending recovered in the asset sale.",
    prop := (800000000 : ℚ) / 1000 = 800000 ∧ (12 : ℚ) / 800 = 0.015,
    verdict := .computed (by norm_num),
    note := "At least $800,000 spent per car sold, and at most 1.5% of the money recovered." },
  { id := "ch13.better-place-hoops", chapter := .ch 13, section_ := "The Distribution Question",
    text := "To buy a Better Place car you needed the company's approval, a home near a swap station, predictable routes and a fueling subscription, so each car was very hard to buy.",
    kind := .argument,
    reading := "Recorded as an assumption. Each hoop is a condition the buyer must meet, and every added condition can only shrink the pool of buyers, which is immediate; how many buyers met all four is empirical.",
    prop := True, verdict := .premise },
  { id := "ch13.prius-billboard", chapter := .ch 13, section_ := "The Distribution Question",
    text := "A customer asked why there was no billboard showing a Prius for 160,000 shekels next to this car for 160,000 plus four years of fuel.",
    kind := .argument,
    reading := "Recorded as reported. Same sticker price, with four years of fuel included in one and not the other, so the Better Place car was cheaper by the cost of the fuel; the step is immediate.",
    prop := True, verdict := .premise },
  -- The Durability Question
  { id := "ch13.last-mover", chapter := .ch 13, section_ := "The Durability Question",
    text := "Each entrepreneur should aim to be the last mover in her market, starting by asking what the world will look like in 10 and 20 years.",
    kind := .normative, reading := "Recorded as an assumption (Chapter 11's last-mover advice).",
    prop := True, verdict := .premise },
  { id := "ch13.evergreen-costs", chapter := .ch 13, section_ := "The Durability Question",
    text := "Evergreen Solar said its costs were below plan and below most Western makers, yet far above its Chinese rivals.",
    kind := .argument,
    reading := "The three comparisons as an ordering of unit costs; one set of costs satisfying all three is exhibited.",
    prop := ∃ china evergreen western planned : ℝ,
      china < evergreen ∧ evergreen < western ∧ evergreen < planned,
    verdict := .witnessed ⟨1, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩,
    note := "Consistent: being cheaper than the West and costlier than China can both be true." },
  { id := "ch13.blame-china", chapter := .ch 13, section_ := "The Durability Question",
    text := "Failed solar companies blamed China: Abound cited aggressive pricing, Energy Conversion Devices sued three Chinese makers for $950 million, and Solyndra's trustees sued them too; the competition was foreseeable.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch13.fracking-trend", chapter := .ch 13, section_ := "The Durability Question",
    text := "Fracked shale was 1.7% of America's natural gas in 2000, 4.1% in 2005 and 34% by 2013; cleantech ignored the trend.",
    kind := .numeric,
    reading := "Growth factors between the dates, and a compound extrapolation of the 2000-2005 rate.",
    prop := (2.4 : ℚ) < 4.1 / 1.7 ∧ (8 : ℚ) < 34 / 4.1 ∧ 4.1 * (4.1 / 1.7) ^ 2 < (34 : ℚ),
    verdict := .computed (by norm_num),
    note := "The share more than doubled in five years, a trend worth watching. Even compounding that rate for ten more years gives under 24%, so the 34% of 2013 beat the trend; the warning was there, its size was not." },
  { id := "ch13.gas-prices", chapter := .ch 13, section_ := "The Durability Question",
    text := "By 2013 gas prices had fallen more than 70% since 2008, wrecking most renewable business models; fracking may not last either, but it doomed those who did not see it coming.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  -- The Secret Question
  { id := "ch13.need-not-opportunity", chapter := .ch 13, section_ := "The Secret Question",
    text := "Cleantech founders assumed that because the world badly needed alternative energy, every kind of cleantech company had a huge business opportunity.",
    kind := .argument,
    reading := "The inference criticized: for any market size, every one of several undifferentiated firms profits. A counter-model is exhibited in which identical products drive price to cost.",
    prop := ¬∀ (M c : ℝ) (n : ℕ), 0 < M → 0 < n → 0 < eachProfit M c c n,
    verdict := .witnessed need_not_opportunity,
    note := "The book's criticism holds: demand alone need not give any firm a profit when the products are the same." },
  { id := "ch13.solar-convention", chapter := .ch 13, section_ := "The Secret Question",
    text := "By 2006 being bullish on solar was conventional (Bush, Bill Gross, Solaria's CEO), and companies such as Q-Cells, Evergreen, SpectraWatt and Energy Innovations went quickly to bankruptcy court.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch13.great-companies-secrets", chapter := .ch 13, section_ := "The Secret Question",
    text := "Great companies have secrets, specific reasons they will succeed that others miss.",
    kind := .definition, reading := "Chapter 8's notion of a secret, recorded as an assumption.",
    prop := True, verdict := .premise },
  -- The Myth of Social Entrepreneurship
  { id := "ch13.social-entrepreneurship", chapter := .ch 13, section_ := "The Myth of Social Entrepreneurship",
    text := "Cleantech was the biggest phenomenon and biggest flop of social entrepreneurship, which tries to combine corporate power with nonprofit aims and 'do well by doing good', and usually does neither.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch13.social-ambiguity", chapter := .ch 13, section_ := "The Myth of Social Entrepreneurship",
    text := "'Socially good' is ambiguous: good for society, or merely seen as good by society?",
    kind := .definition,
    reading := "Two predicates on projects: good for society, and seen as good. Projects are exhibited where they come apart in each direction.",
    prop := ∃ p q : Project, p.seenAsGood = true ∧ p.goodForSociety = false ∧
      q.goodForSociety = true ∧ q.seenAsGood = false,
    verdict := .witnessed social_ambiguity,
    note := "The two senses can come apart in both directions, so the book is right to call the word ambiguous." },
  { id := "ch13.applause-conventional", chapter := .ch 13, section_ := "The Myth of Social Entrepreneurship",
    text := "Anything that every audience applauds must be conventional, as the general idea of green energy is.",
    kind := .argument,
    reading := "Recorded as an assumption. With 'conventional' meaning every audience approves and a secret (Chapter 8) meaning some do not, the claim holds by definition.",
    prop := True, verdict := .premise,
    note := "It ties the section to Chapter 8: a universally applauded goal cannot be a secret." },
  { id := "ch13.sameness", chapter := .ch 13, section_ := "The Myth of Social Entrepreneurship",
    text := "What holds progress back is not the gap between greedy corporations and good nonprofits but how alike they both are; cleantech made hundreds of undifferentiated products for one overbroad goal.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch13.different-is-good", chapter := .ch 13, section_ := "The Myth of Social Entrepreneurship",
    text := "Being different is what really benefits society, and it is also what lets a business profit from a monopoly on a new market; the best projects tend to be overlooked.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "Tesla, which 'rode the social buzz' better than anyone, was not overlooked; the word 'likely' keeps this from conflicting with the Tesla section." },
  -- Tesla: 7 for 7
  { id := "ch13.tesla-thriving", chapter := .ch 13, section_ := "Tesla: 7 for 7",
    text := "Tesla is one of the few cleantech companies started in the 2000s that is thriving today.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch13.tesla-instructive", chapter := .ch 13, section_ := "Tesla: 7 for 7",
    text := "Tesla got all seven questions right, so its success is instructive.",
    kind := .argument,
    reading := "'Instructive' read as evidence for the scorecard's sufficiency rule ('nail all seven and you succeed'). Test: does every population containing the chapter's cases obey that rule?",
    prop := casesEstablishSufficiency,
    verdict := .repaired sufficiencyIfNoHiddenSevens survivorship_refuted sufficiency_repaired,
    flaw := some .survivorship,
    note := "The chapter studies failures with bad answers and one survivor with good answers, picked after the outcome was known. A company with seven good answers that failed would break the rule, and the chapter never looks for one. The rule holds on the cases shown, and would hold in general only if no such company exists." },
  { id := "ch13.tesla-technology", chapter := .ch 13, section_ := "Tesla: 7 for 7",
    text := "Tesla's technology is so good that Daimler, Mercedes-Benz and Toyota use its parts, and Consumer Reports rated the Model S above any car it had reviewed.",
    kind := .argument,
    reading := "Test whether this evidence meets the chapter's engineering bar, an order of magnitude over the nearest substitute. A counter-model is exhibited: a top rating without a 10x margin.",
    prop := ¬∀ (rivals : List ℝ) (t : ℝ), (∀ s ∈ rivals, s < t) → ∀ s ∈ rivals, 10 * s ≤ t,
    verdict := .witnessed top_rank_not_ten_x,
    note := "The evidence shows Tesla was best, not that it was 10x better. Chapter 5 counts superior integrated design as a route to 10x and admits such gains are hard to measure, so this is a gap in the evidence, not a flaw in logic." },
  { id := "ch13.tesla-timing-dates", chapter := .ch 13, section_ := "Tesla: 7 for 7",
    text := "Tesla secured its Department of Energy loan in January 2010, about a year and a half before Solyndra imploded.",
    kind := .numeric,
    reading := "Solyndra stopped operating at the end of August 2011 and filed for bankruptcy in September 2011 (a date from outside the book): about 20 months after January 2010. 'About a year and a half' read as 15 to 21 months.",
    prop := (1.25 : ℚ) ≤ 20 / 12 ∧ (20 : ℚ) / 12 ≤ 1.75,
    verdict := .computed (by norm_num) },
  { id := "ch13.tesla-loan-size", chapter := .ch 13, section_ := "Tesla: 7 for 7",
    text := "Tesla got a $465 million loan; a half-billion-dollar subsidy was unthinkable before and is unthinkable now.",
    kind := .numeric,
    reading := "'Half-billion' read as a round figure for $465 million: the loan as a share of half a billion. 'Subsidy' read loosely as government financial support.",
    prop := (465 : ℚ) / 500 = 0.93,
    verdict := .computed (by norm_num),
    note := "The loan is 93% of half a billion, so the rounding is fair. Strictly, the subsidy in a loan is the interest saved, not the principal; read loosely, the claim stands." },
  { id := "ch13.tesla-one-moment", chapter := .ch 13, section_ := "Tesla: 7 for 7",
    text := "Where others saw subsidies flowing indefinitely, Musk saw a one-time opportunity, and there was only one moment when such a loan was possible.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch13.roadster-revenue", chapter := .ch 13, section_ := "Tesla: 7 for 7",
    text := "Tesla sold only about 3,000 Roadsters, but at $109,000 each that is not trivial.",
    kind := .numeric, reading := "Revenue = units times price.",
    prop := (3000 : ℚ) * 109000 = 327000000,
    verdict := .computed (by norm_num),
    note := "About $327 million." },
  { id := "ch13.tesla-small-first", chapter := .ch 13, section_ := "Tesla: 7 for 7",
    text := "Tesla started with a tiny submarket it could dominate, high-end electric sports cars, then took the luxury electric sedan market, selling more than 20,000 sedans in 2013.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch13.tesla-team", chapter := .ch 13, section_ := "Tesla: 7 for 7",
    text := "Tesla's CEO is the consummate engineer and salesman, and his team is good at both.",
    kind := .argument,
    reading := "Check against the People section: real technologists do not wear suits, and good salespeople do not look like salespeople. A model is exhibited with Musk as an engineer who sells well without looking like a salesman, in which both rules hold.",
    prop := realTechNoSuit bookExecs ∧ bestSalesHidden bookExecs ∧
      musk.goodAtSales = true ∧ musk.technologist = true,
    verdict := .witnessed musk_reconciled,
    note := "No conflict with 'if he looks like a salesman, he's probably bad at sales': that rule is about looking like one, not being one." },
  { id := "ch13.tesla-distribution", chapter := .ch 13, section_ := "Tesla: 7 for 7",
    text := "Tesla sells and services cars in its own stores: higher up-front cost than dealerships, but it saves money in the long run.",
    kind := .argument,
    reading := "Own stores: higher fixed cost, lower cost per car. 'Long run' read as high enough volume.",
    prop := ∀ FT FD mT mD : ℝ, mT < mD → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → FT + mT * n < FD + mD * n,
    verdict := .proved own_stores_pay_off,
    note := "Valid whenever the cost per car is lower; the book gives no figures, so the break-even volume is unknown." },
  { id := "ch13.tesla-durability", chapter := .ch 13, section_ := "Tesla: 7 for 7",
    text := "Tesla started ahead and moves faster than anyone, so its lead should grow.",
    kind := .argument,
    reading := "Positions grow linearly; Tesla's pace is higher. A head start is not even needed for the gap to grow.",
    prop := ∀ a b va vb : ℝ, vb < va → StrictMono fun t : ℝ => (a + va * t) - (b + vb * t),
    verdict := .proved lead_widens },
  { id := "ch13.tesla-secret", chapter := .ch 13, section_ := "Tesla: 7 for 7",
    text := "Tesla's secret: fashion drove interest in cleantech, so it built cars that made drivers look cool, period.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "Tesla profited from the 'seen as good' sense of social good that the previous section calls a trap; the two sections fit because Tesla used the convention without relying on it for differentiation." },
  -- Energy 2.0
  { id := "ch13.nothing-inherently-wrong", chapter := .ch 13, section_ := "Energy 2.0",
    text := "Tesla's success proves there was nothing inherently wrong with cleantech.",
    kind := .argument,
    reading := "'Inherently wrong' read as: every cleantech company fails.",
    prop := ∀ cs, tesla ∈ cs → ¬inherentlyDoomed cs,
    verdict := .proved nothing_inherently_wrong,
    note := "One success is enough to refute a universal claim of doom, so 'proves' is justified here." },
  { id := "ch13.master-resource", chapter := .ch 13, section_ := "Energy 2.0",
    text := "Energy is the master resource, and the world really will need new sources of it as more people aim to live as Americans do.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch13.redistribution", chapter := .ch 13, section_ := "Energy 2.0",
    text := "The world lacks the resources either to copy old methods everywhere or to reach prosperity by redistribution.",
    kind := .argument,
    reading := "Premise: total resources fall short of N people times the comfortable level u. Conclusion: no division gives everyone u.",
    prop := ∀ (N : ℕ) (x : Fin N → ℝ) (u : ℝ), ∑ i, x i < N * u → ∃ i, x i < u,
    verdict := .proved redistribution_cannot,
    note := "Valid. The premise is the empirical part." },
  { id := "ch13.indefinite-bubble", chapter := .ch 13, section_ := "Energy 2.0",
    text := "Indefinitely optimistic investors funded cleantech companies without specific plans, and the result was a bubble with the same shape as the NASDAQ a decade earlier.",
    kind := .empirical, reading := "Recorded as an assumption; the chart is not in the text.",
    prop := True, verdict := .premise },
  { id := "ch13.no-sector-enough", chapter := .ch 13, section_ := "Energy 2.0",
    text := "However important a sector is, just joining it never builds a great company; only a better solution to a specific energy problem makes money.",
    kind := .argument,
    reading := "Recorded as an assumption: participating without differentiation means identical products, and competition then drives price to cost. Profit is then zero at every market size, which is immediate, so the claim rests on the premise.",
    prop := True, verdict := .premise },
  { id := "ch13.dotcom-dream", chapter := .ch 13, section_ := "Energy 2.0",
    text := "The dream of the 1990s was right: skeptics of the internet looked prescient in 2001 and look foolish today.",
    kind := .argument,
    reading := "Both judgments are tied to a date. A judgment by date is exhibited that is right in 2001 and wrong in 2014.",
    prop := ∃ skepticRight : ℕ → Bool, skepticRight 2001 = true ∧ skepticRight 2014 = false,
    verdict := .witnessed ⟨fun y => decide (y ≤ 2001), rfl, rfl⟩,
    note := "No conflict: the same view can be right at one date and wrong at another." },
  { id := "ch13.think-small", chapter := .ch 13, section_ := "Energy 2.0",
    text := "Paradoxically, the challenge for Energy 2.0 is to think small: start with a niche such as diesel replacement on remote islands or modular reactors for military bases, as Facebook started with one campus.",
    kind := .argument,
    reading := "Small refers to the first market and big to the eventual one. Market sizes are exhibited with a small first market and a large final one.",
    prop := ∃ first final : ℝ, first ≤ 1 ∧ 1000 ≤ final ∧ first < final,
    verdict := .witnessed ⟨1, 1000, by norm_num, by norm_num, by norm_num⟩,
    note := "Not a real paradox: thinking small about the first market and big about the last are about different times." },
  { id := "ch13.consistent", chapter := .ch 13, section_ := "Energy 2.0",
    text := "The chapter's premises can all hold together.",
    kind := .argument,
    reading := "One model is exhibited: the charitable scorecard rules, most cleantech companies failing, the chapter's cases (Tesla included), suits only among failures, the People section's two rules with Musk, and resources short of universal comfort.",
    prop := ∃ cs es people total u, ch13Premises cs es people total u,
    verdict := .witnessed ch13_consistent,
    note := "Consistent once 'any one mistake is enough to doom' is read as 'can doom' (see ch13.one-mistake-vs-five-or-six)." }
]

end ZeroToLean.Ch13
