import Mathlib
import ZeroToLean.Core

/-!
# Cross-chapter checks

Each chapter file checks its own chapter. This file puts statements from different
chapters side by side and asks whether they can all hold at once.

1. Preface "no formula for success" against Chapter 13 "nail all seven and you'll succeed".
2. Chapter 2 "a bad plan is better than no plan" against Chapter 13 "any one mistake is enough
   to doom your company".
3. Preface "no formula" against Chapter 7's Rule 1 (no clash: a filter is not a recipe).
4. Chapter 3's defence of monopoly by creative destruction against Chapter 5's "last mover".
5. The book's advice to escape competition, followed by a whole readership at once.
6. Chapter 6 "you are not a lottery ticket" against Chapter 7's admission that nobody can tell
   which pick will dominate.
7. Chapter 3 "each happy company solves a unique problem" against Chapter 11 "distribution
   alone can create a monopoly with no product differentiation".
-/

namespace ZeroToLean.CrossChapter

/-! ## 1 and 3. Formulas, the seven questions and Rule 1 -/

/-- Plans, which of them succeed, and which properties of a plan a founder can check while
planning, before the outcome is known. -/
structure FormulaWorld where
  Plan : Type
  succeeds : Plan → Prop
  checkable : (Plan → Prop) → Prop

/-- A formula for success: a property one can check in advance that guarantees success and
that some plan has. -/
def isFormula (W : FormulaWorld) (F : W.Plan → Prop) : Prop :=
  W.checkable F ∧ (∀ p, F p → W.succeeds p) ∧ ∃ p, F p

/-- Preface: no formula for success can exist. -/
def noFormula (W : FormulaWorld) : Prop := ¬∃ F, isFormula W F

/-- Chapter 13: if you nail all seven questions you'll succeed, and Tesla nailed all seven. -/
def nailAllSeven (W : FormulaWorld) (nails : W.Plan → Prop) : Prop :=
  (∀ p, nails p → W.succeeds p) ∧ ∃ p, nails p

theorem formula_clash (W : FormulaWorld) (nails : W.Plan → Prop) :
    ¬(noFormula W ∧ nailAllSeven W nails ∧ W.checkable nails) :=
  fun ⟨hno, ⟨hs, he⟩, hc⟩ => hno ⟨nails, hc, hs, he⟩

/-- A plan has a visible part (what can be checked while planning) and a hidden part (how the
world turns out). Only properties of the visible part are checkable. Success needs both. -/
def visibleWorld : FormulaWorld where
  Plan := Bool × Bool
  succeeds p := p.1 = true ∧ p.2 = true
  checkable F := ∀ v h h', F (v, h) ↔ F (v, h')

theorem visibleWorld_noFormula : noFormula visibleWorld := by
  rintro ⟨F, hc, hs, ⟨⟨v, h⟩, hF⟩⟩
  have hF' : F (v, false) := (hc v h false).mp hF
  have := hs (v, false) hF'
  simp [visibleWorld] at this

/-- "Nailing all seven" in this world depends on the hidden part, so it cannot be checked in
advance. -/
def nailsVisible : visibleWorld.Plan → Prop := fun p => p.1 = true ∧ p.2 = true

theorem nails_not_checkable : ¬visibleWorld.checkable nailsVisible := by
  intro h
  have := (h true true false).mp ⟨rfl, rfl⟩
  simp [nailsVisible] at this

theorem formula_reconciled :
    ∃ (W : FormulaWorld) (nails : W.Plan → Prop),
      noFormula W ∧ nailAllSeven W nails ∧ ¬W.checkable nails :=
  ⟨visibleWorld, nailsVisible, visibleWorld_noFormula,
    ⟨fun _ h => h, ⟨(true, true), rfl, rfl⟩⟩, nails_not_checkable⟩

/-- Rule 1 (Chapter 7) is a filter: every success could have returned the fund, the filter can
be checked in advance, and it rules some companies out. It is compatible with "no formula". -/
def couldReturnFund : visibleWorld.Plan → Prop := fun p => p.1 = true

theorem rule_one_consistent :
    ∃ (W : FormulaWorld) (rule : W.Plan → Prop),
      noFormula W ∧ W.checkable rule ∧ (∀ p, W.succeeds p → rule p) ∧ ∃ p, ¬rule p :=
  ⟨visibleWorld, couldReturnFund, visibleWorld_noFormula,
    fun _ _ _ => Iff.rfl, fun _ h => h.1, ⟨(false, false), by simp [couldReturnFund]⟩⟩

/-! ## 2. A bad plan against one fatal mistake

`s g` is the chance of success for a plan with `g` good answers out of seven. No plan at all
has zero good answers ("starting companies with zero good answers"). -/

/-- Chapter 2: every bad plan (at least one good answer, fewer than seven) beats no plan. -/
def badPlanBeatsNone (s : ℕ → ℚ) : Prop := ∀ g, 1 ≤ g → g < 7 → s 0 < s g

/-- Chapter 13, literally: any one mistake is enough to doom the company. -/
def oneMistakeDooms (s : ℕ → ℚ) : Prop := ∀ g, g < 7 → s g = 0

theorem plan_clash : ¬∃ s : ℕ → ℚ, badPlanBeatsNone s ∧ oneMistakeDooms s := by
  rintro ⟨s, hb, hd⟩
  have h := hb 1 le_rfl (by norm_num)
  rw [hd 0 (by norm_num), hd 1 (by norm_num)] at h
  exact lt_irrefl 0 h

/-- Chapter 13, charitably: seven good answers succeed, five or six might work, zero is hoping
for a miracle, and one mistake can still be fatal (six good answers is not a sure thing). -/
def scorecardCharitable (s : ℕ → ℚ) : Prop :=
  s 7 = 1 ∧ 0 < s 5 ∧ 0 < s 6 ∧ s 6 < 1 ∧ s 0 = 0

theorem plan_reconciled : ∃ s : ℕ → ℚ, badPlanBeatsNone s ∧ scorecardCharitable s := by
  refine ⟨fun g => (g : ℚ) / 7, ?_, ?_⟩
  · intro g h1 _
    have : (1 : ℚ) ≤ g := by exact_mod_cast h1
    simp only [Nat.cast_zero, zero_div]
    positivity
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ## 4. Last mover against creative destruction

`holder t` is the firm holding the monopoly in one market at time `t` (in years). -/

/-- Chapter 3: "the history of progress is a history of better monopoly businesses replacing
incumbents" — every holder is eventually replaced. -/
def alwaysReplaced (holder : ℕ → ℕ) : Prop := ∀ t, ∃ t' > t, holder t' ≠ holder t

/-- Chapter 5, literally: make the *last* great development in the market, so that no one
unseats you. -/
def lastMoverForever (holder : ℕ → ℕ) : Prop := ∃ f t₀, ∀ t ≥ t₀, holder t = f

theorem lastMover_clash : ¬∃ holder, alwaysReplaced holder ∧ lastMoverForever holder := by
  rintro ⟨holder, hr, f, t₀, hl⟩
  obtain ⟨t', ht', hne⟩ := hr t₀
  exact hne ((hl t' (le_of_lt ht')).trans (hl t₀ le_rfl).symm)

/-- Chapter 5, as the text qualifies it: "years or even decades of monopoly profits". -/
def lastMoverFor (H : ℕ) (holder : ℕ → ℕ) : Prop := ∃ f t₀, ∀ t, t₀ ≤ t → t < t₀ + H → holder t = f

theorem lastMover_reconciled :
    ∃ holder : ℕ → ℕ, alwaysReplaced holder ∧ lastMoverFor 30 holder := by
  refine ⟨fun t => t / 30, ?_, ⟨0, 0, ?_⟩⟩
  · intro t
    refine ⟨t + 30, by omega, ?_⟩
    simp only [ne_eq]
    rw [Nat.add_div_right t (by norm_num : 0 < 30)]
    omega
  · intro t _ ht
    exact Nat.div_eq_of_lt (by omega)

/-! ## 5. Escaping competition, as a crowd -/

/-- A reader is alone in their market: nobody else chose it. -/
def alone {R M : Type} (choice : R → M) (r : R) : Prop := ∀ s, s ≠ r → choice s ≠ choice r

/-- Readers who apply the same rule to the same public information all choose the same market,
so with two or more readers nobody is alone. -/
theorem crowd_never_alone {R M I : Type} (rule : I → M) (info : I) (r s : R) (hrs : s ≠ r) :
    ¬alone (fun _ : R => rule info) r :=
  fun h => h s hrs rfl

/-- The advice works for everyone who follows it, acting on what all readers know. -/
def adviceWorksForAll : Prop :=
  ∀ (R M I : Type) (rule : I → M) (info : I), ∀ r : R, alone (fun _ : R => rule info) r

theorem crowd_refuted : ¬adviceWorksForAll := by
  intro h
  exact crowd_never_alone (R := Bool) (fun _ : Unit => ()) () true false (by decide)
    (h Bool Unit Unit (fun _ => ()) () true)

/-- With private information (a secret in Chapter 8's sense) and at least as many markets as
readers, every reader can be alone. -/
def adviceWorksWithSecrets : Prop :=
  ∀ (R M : Type) [Fintype R] [Fintype M], Fintype.card R ≤ Fintype.card M →
    ∃ privateChoice : R → M, ∀ r, alone privateChoice r

theorem crowd_repaired : adviceWorksWithSecrets := by
  intro R M _ _ h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨e, fun r s hs heq => hs (e.injective heq)⟩

/-! ## 6. Luck inside the pool

Chapter 7: nobody can know ex ante which company will succeed; a disciplined portfolio's picks
"look very similar in the early stages"; after ten years one dominates. `winner ω` is the pick
that dominates in state of the world `ω`. -/

/-- Not a lottery: the dominant pick can be named in advance. -/
def predictable {Ω P : Type} (winner : Ω → P) : Prop := ∃ g : P, ∀ ω, winner ω = g

/-- Read Chapter 6 as covering the investor too: whenever every pick can dominate, the
dominant one could still have been named in advance. -/
def notALotteryForInvestors : Prop :=
  ∀ winner : Fin 2 → Fin 2, (∀ c, ∃ ω, winner ω = c) → predictable winner

theorem lottery_refuted : ¬notALotteryForInvestors := by
  intro h
  obtain ⟨g, hg⟩ := h id (fun c => ⟨c, rfl⟩)
  have h0 := hg 0
  have h1 := hg 1
  simp at h0 h1
  rw [← h0] at h1
  exact absurd h1 (by decide)

/-- Skill decides who is in the pool (companies outside it never win); chance, relative to
what the investor knows, decides which member wins. Companies 0 and 1 pass Rule 1;
company 2 does not. -/
def skillGatesChancePicks : Prop :=
  ∃ winner : Fin 2 → Fin 3,
    (∀ ω, (winner ω).val < 2) ∧
    (∀ c : Fin 3, c.val < 2 → ∃ ω, winner ω = c) ∧
    (∀ c : Fin 3, ∃ ω, winner ω ≠ c)

theorem lottery_repaired : skillGatesChancePicks :=
  ⟨Fin.castSucc, by decide, by decide, by decide⟩

/-! ## 7. A unique problem against a distribution monopoly -/

structure Firm where
  differentiatedProduct : Bool
  superiorDistribution : Bool

/-- Chapter 3: a firm succeeds to the extent it does something others cannot. -/
def doesWhatOthersCannot (f : Firm) : Prop := f.differentiatedProduct = true ∨ f.superiorDistribution = true

/-- Chapter 3, read narrowly: each happy company earns its monopoly by solving a unique
(customer) problem, i.e. with a differentiated product. -/
def uniqueProblem (f : Firm) : Prop := f.differentiatedProduct = true

/-- Chapter 11: distribution alone can create a monopoly with no product differentiation. -/
def distributionMonopoly : Firm := ⟨false, true⟩

theorem distribution_clash :
    ¬((∀ f, doesWhatOthersCannot f → uniqueProblem f) ∧
      doesWhatOthersCannot distributionMonopoly ∧ ¬uniqueProblem distributionMonopoly) := by
  rintro ⟨h, hd, hu⟩
  exact hu (h _ hd)

theorem distribution_reconciled :
    (∀ f, doesWhatOthersCannot f → doesWhatOthersCannot f) ∧
      doesWhatOthersCannot distributionMonopoly ∧ ¬uniqueProblem distributionMonopoly :=
  ⟨fun _ h => h, Or.inr rfl, by simp [uniqueProblem, distributionMonopoly]⟩

/-! ## The ledger -/

open ZeroToLean in
def ledger : List Claim := [
  { id := "x.no-formula-vs-seven-questions", chapter := .cross,
    section_ := "Preface; Ch 13 Seeing Green",
    text := "The Preface says the book offers no formula for success and none can exist. Chapter 13 says: if you nail all seven questions, you'll master fortune and succeed.",
    kind := .argument,
    reading := "A formula is a property of a plan that can be checked while planning and guarantees success. Chapter 13 asks every business plan to address the seven questions, so we read 'nailing them' as checkable in advance.",
    prop := ∃ (W : FormulaWorld) (nails : W.Plan → Prop),
      noFormula W ∧ nailAllSeven W nails ∧ W.checkable nails,
    verdict := .repaired
      (∃ (W : FormulaWorld) (nails : W.Plan → Prop),
        noFormula W ∧ nailAllSeven W nails ∧ ¬W.checkable nails)
      (fun ⟨W, n, h⟩ => formula_clash W n h) formula_reconciled,
    flaw := some .equivocation, minor := true,
    note := "A sufficient test can coexist with having no recipe that produces passing plans, so the clash needs 'formula' in a sense the Preface does not use. The real tension is that 'nail all seven and you'll succeed' sounds like the guarantee the Preface disclaims, and the chapter's evidence does not support it." },
  { id := "x.bad-plan-vs-one-mistake", chapter := .cross,
    section_ := "Ch 2 Lessons Learned; Ch 13 Seeing Green",
    text := "Chapter 2: a bad plan is better than no plan. Chapter 13: any one mistake is enough to doom your company.",
    kind := .argument,
    reading := "s(g) is the chance of success with g good answers of seven; a bad plan has between one and six. Chapter 13 read charitably: seven succeeds, five or six might work, one mistake can still be fatal.",
    prop := ∃ s : ℕ → ℚ, badPlanBeatsNone s ∧ scorecardCharitable s,
    verdict := .witnessed plan_reconciled,
    note := "Read 'doom' as 'can doom', as Chapter 13's 'five or six correct might work' requires, and success rising with good answers (g/7) satisfies both chapters. The literal 'any one mistake dooms' clashes with Chapter 2 too (theorem plan_clash), but that is the same slip already flagged at ch13.one-mistake-vs-five-or-six, and Chapter 2's 'no plan' means indefinite iteration, not a scorecard of zero." },
  { id := "x.rule-one-not-a-formula", chapter := .cross,
    section_ := "Preface; Ch 7 Follow the Money",
    text := "Chapter 7's Rule 1 (invest only in companies that could return the whole fund) is a rule for success, yet the Preface says there is no formula.",
    kind := .argument,
    reading := "Rule 1 is a necessary condition that can be checked in advance; a formula is a sufficient one. We exhibit a world with Rule 1 and no formula.",
    prop := ∃ (W : FormulaWorld) (rule : W.Plan → Prop),
      noFormula W ∧ W.checkable rule ∧ (∀ p, W.succeeds p → rule p) ∧ ∃ p, ¬rule p,
    verdict := .witnessed rule_one_consistent,
    note := "No clash. A filter that rules out losers is not a recipe for winners. This is the line the seven questions cross when Chapter 13 states them as sufficient." },
  { id := "x.last-mover-vs-creative-destruction", chapter := .cross,
    section_ := "Ch 3 Monopoly Capitalism; Ch 5 The Last Will Be First",
    text := "Chapter 3 defends monopolies because better monopolies keep replacing incumbents. Chapter 5 says to be the last mover, making the last great development in a market.",
    kind := .argument,
    reading := "Replacement: every holder of the market is eventually unseated. Last mover, as the text qualifies it: one firm holds the market for a stretch of decades (30 years in the model).",
    prop := ∃ holder : ℕ → ℕ, alwaysReplaced holder ∧ lastMoverFor 30 holder,
    verdict := .witnessed lastMover_reconciled,
    note := "No clash: Chapter 5 limits the prize to 'years or even decades', which is consistent with eventual replacement. A last mover that is never unseated would contradict Chapter 3's defence (theorem lastMover_clash), but the text rules that reading out. Whether decades-long monopolies slow progress meanwhile is the gap flagged at ch03.replacement-argument." },
  { id := "x.contrarian-crowd", chapter := .cross,
    section_ := "Ch 1; Ch 3; Ch 4; Ch 8",
    text := "The book's advice to escape competition and find the market nobody else is in, followed by everyone who reads it.",
    kind := .argument,
    reading := "Readers act on private information, as the book's secrets chapter asks. With at least as many markets as readers, each can be alone.",
    prop := adviceWorksWithSecrets,
    verdict := .proved crowd_repaired,
    note := "The book's advice presupposes private information (your own secret), and with it every reader can be alone in a market. A note on crowding, not a flaw: readers who applied one shared rule to the same public information would all land in the same market (theorem crowd_refuted), but that is not what the book advises." },
  { id := "x.lottery-inside-the-pool", chapter := .cross,
    section_ := "Ch 6 You Are Not a Lottery Ticket; Ch 7 Follow the Money",
    text := "Chapter 6: you are not a lottery ticket. Chapter 7: nobody can know ex ante which company will succeed, a disciplined portfolio's picks look very similar early on, and one comes to dominate.",
    kind := .argument,
    reading := "Two stages: skill decides which companies enter the pool; which pool member dominates varies with the state of the world.",
    prop := skillGatesChancePicks,
    verdict := .witnessed lottery_repaired,
    note := "Skill choosing the pool (Rule 1) and chance deciding within it fits both chapters: companies outside the pool never win, and the investor cannot name the winner inside it (theorem lottery_refuted). Chapter 6's 'luck or skill' framing is stark, but it is addressed to founders, and the book never denies chance." },
  { id := "x.unique-problem-vs-distribution", chapter := .cross,
    section_ := "Ch 3 All Happy Companies Are Different; Ch 11 How to Sell a Product",
    text := "Chapter 3: each happy company earns a monopoly by solving a unique problem. Chapter 11: superior distribution alone can create a monopoly with no product differentiation.",
    kind := .argument,
    reading := "Narrow: 'solving a unique problem' means a differentiated product. Broad: Chapter 3's own 'does something others cannot', which includes distribution.",
    prop := (∀ f, doesWhatOthersCannot f → uniqueProblem f) ∧
      doesWhatOthersCannot distributionMonopoly ∧ ¬uniqueProblem distributionMonopoly,
    verdict := .repaired
      ((∀ f, doesWhatOthersCannot f → doesWhatOthersCannot f) ∧
        doesWhatOthersCannot distributionMonopoly ∧ ¬uniqueProblem distributionMonopoly)
      distribution_clash distribution_reconciled,
    flaw := some .equivocation, minor := true,
    note := "Minor. A monopoly built on distribution alone solves the same customer problem as its rivals, so it is no counterexample to Chapter 11 only if 'unique problem' is widened to 'anything others cannot do'. Chapter 3 uses both phrasings, and only the wide one survives Chapter 11." }
]

end ZeroToLean.CrossChapter
