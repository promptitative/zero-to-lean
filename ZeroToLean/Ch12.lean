import Mathlib
import ZeroToLean.Core

/-!
# Chapter 12: Man and Machine

Concepts: substitution against complementarity, "globalization means substitution, technology
means complementarity", comparative advantage, competition for resources, the PayPal fraud
system (Igor) and Palantir, the ideology of computer science ("machine learning", "big data"),
and strong AI.

Main findings:
* Comparative advantage (two agents, two tasks) gives gains from trade even when one side is
  better at both tasks, and the gains grow with the gap between the agents' productivity
  ratios. The book's "computers are categorically different" is exactly the ratio condition
  Ricardo needs; a mere difference in power (better at everything by the same factor) gives no
  gains.
* "Computers compete for neither jobs nor resources" holds on the demand side but not on the
  supply side: a machine that does a repetitive task for nominal electricity cuts that task's
  pay just as cheap foreign labor did, which is the book's own account of why trade hurt many
  workers.
* "Humans were even more important than the software, without whom it would be useless" does
  not follow: when both inputs are needed, each is equally necessary.
* By the book's own Ricardian logic, strong AI that beats humans on every dimension would not by
  itself make humans useless as trading partners.
-/

namespace ZeroToLean.Ch12

noncomputable section

/-! ## Comparative advantage -/

/-- Output per hour of two agents at two tasks: `a1 a2` for agent A, `b1 b2` for agent B. -/
structure Producers where
  a1 : ℝ
  a2 : ℝ
  b1 : ℝ
  b2 : ℝ

/-- Gains from trade exist: shifting A's time toward task 1 and B's toward task 2 raises the
output of both tasks. -/
def gainsExist (p : Producers) : Prop :=
  ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ 0 < p.a1 * δ - p.b1 * ε ∧ 0 < p.b2 * ε - p.a2 * δ

/-- Ricardo: if the productivity ratios differ, there are gains from trade, whatever the
absolute levels. -/
theorem comparative_advantage (p : Producers) (h1 : 0 < p.a1) (h2 : 0 < p.a2) (h3 : 0 < p.b1)
    (h4 : 0 < p.b2) (hc : p.a2 * p.b1 < p.a1 * p.b2) : gainsExist p := by
  have ha1 : p.a1 ≠ 0 := h1.ne'
  have ha2 : p.a2 ≠ 0 := h2.ne'
  refine ⟨(p.a2 * p.b1 + p.a1 * p.b2) / (2 * p.a1 * p.a2), 1,
    div_pos (add_pos (mul_pos h2 h3) (mul_pos h1 h4)) (mul_pos (mul_pos two_pos h1) h2),
    one_pos, ?_, ?_⟩
  · have e : p.a1 * ((p.a2 * p.b1 + p.a1 * p.b2) / (2 * p.a1 * p.a2)) - p.b1 * 1
        = (p.a1 * p.b2 - p.a2 * p.b1) / (2 * p.a2) := by
      field_simp
      ring
    rw [e]
    apply div_pos <;> linarith
  · have e : p.b2 * 1 - p.a2 * ((p.a2 * p.b1 + p.a1 * p.b2) / (2 * p.a1 * p.a2))
        = (p.a1 * p.b2 - p.a2 * p.b1) / (2 * p.a1) := by
      field_simp
      ring
    rw [e]
    apply div_pos <;> linarith

/-- With equal productivity ratios there is no reallocation that raises both outputs: the two
agents are perfect substitutes. -/
theorem no_gains_equal_ratios (p : Producers) (h1 : 0 < p.a1) (h2 : 0 < p.a2)
    (heq : p.a2 * p.b1 = p.a1 * p.b2) : ¬gainsExist p := by
  rintro ⟨δ, ε, _, _, g1, g2⟩
  have e1 := mul_pos h2 g1
  have e2 := mul_pos h1 g2
  have e3 : p.a2 * p.b1 * ε = p.a1 * p.b2 * ε := by rw [heq]
  nlinarith

/-- Keep task 1's output fixed: B moves `ε` hours to task 2 and A covers task 1. The extra task-2
output. -/
def gainAtFixedTask1 (p : Producers) (ε : ℝ) : ℝ := ε * (p.b2 - p.a2 * p.b1 / p.a1)

/-- The gain is proportional to the gap between the two agents' productivity ratios. -/
theorem gain_is_ratio_gap (p : Producers) (ε : ℝ) (h1 : p.a1 ≠ 0) (h3 : p.b1 ≠ 0) :
    gainAtFixedTask1 p ε = ε * p.b1 * (p.b2 / p.b1 - p.a2 / p.a1) := by
  unfold gainAtFixedTask1
  field_simp

/-- If the computer beats the human at task 1 and the human beats the computer at task 2, their
ratios differ, so there are gains from working together. -/
theorem neither_dominates_gains (h1 h2 c1 c2 : ℝ) (hh1 : 0 < h1) (hc2 : 0 < c2) (hc : h1 < c1)
    (hh : c2 < h2) : gainsExist ⟨c1, c2, h1, h2⟩ := by
  have hh2 : 0 < h2 := lt_trans hc2 hh
  have k1 : c2 * h1 < h2 * h1 := mul_lt_mul_of_pos_right hh hh1
  have k2 : h2 * h1 < h2 * c1 := mul_lt_mul_of_pos_left hc hh2
  refine comparative_advantage ⟨c1, c2, h1, h2⟩ ?_ hc2 hh1 hh2 ?_
  · show 0 < c1
    linarith
  · show c2 * h1 < c1 * h2
    linarith

/-! ## Competition for resources and for jobs -/

/-- Price of a good in fixed supply `S` when `buyers` each want `q` units. -/
def price (buyers q S : ℝ) : ℝ := buyers * q / S

theorem more_buyers_higher_price (n q S : ℝ) (hq : 0 < q) (hS : 0 < S) :
    price n q S < price (n + 1) q S := by
  unfold price
  apply div_lt_div_of_pos_right _ hS
  linarith

theorem demand_side :
    (∀ n q S : ℝ, 0 < q → 0 < S → price n q S < price (n + 1) q S) ∧
      ∀ n q S : ℝ, price (n + 0) q S = price n q S :=
  ⟨more_buyers_higher_price, fun n q S => by rw [add_zero]⟩

/-- The pay a task commands is the lower of the domestic worker's cost and the rival's. -/
def taskPay (domesticCost rivalCost : ℝ) : ℝ := min domesticCost rivalCost

/-- As stated: computers do not compete for jobs, i.e. a computer that can do a task more
cheaply leaves the human's pay for it unchanged. -/
def computersNeverCutPay : Prop := ∀ w c : ℝ, 0 < c → c < w → taskPay w c = w

theorem never_cut_refuted : ¬computersNeverCutPay := by
  intro h
  have := h 2 1 one_pos one_lt_two
  unfold taskPay at this
  norm_num at this

/-- What holds: on the supply side a cheaper rival cuts the task's pay whether it is a person or
a machine; on the demand side computers add no buyers, so prices stay put. -/
def sameSupplyMechanismDemandDiffers : Prop :=
  (∀ w c : ℝ, c < w → taskPay w c = c) ∧ ∀ n q S : ℝ, price (n + 0) q S = price n q S

theorem same_supply_mechanism : sameSupplyMechanismDemandDiffers :=
  ⟨fun _ _ h => min_eq_right h.le, demand_side.2⟩

/-! ## Complements in production -/

/-- Team output: hours of human judgment `j` times data processed, where data comes from
computers `c` or slowly from human hours `d` (`e` per hour). -/
def teamOutput (e j d c : ℝ) : ℝ := j * (c + e * d)

/-- Task-level substitution: one more unit of computer replaces `1/e` human hours of data work
and leaves output unchanged. -/
theorem task_substitution (e j d c : ℝ) (he : e ≠ 0) :
    teamOutput e j (d - 1 / e) (c + 1) = teamOutput e j d c := by
  unfold teamOutput
  field_simp
  ring

/-- Complementarity: an extra hour of human judgment is worth more when there are more
computers. -/
theorem judgment_complement (e j d c c' : ℝ) (h : c < c') :
    teamOutput e (j + 1) d c - teamOutput e j d c <
      teamOutput e (j + 1) d c' - teamOutput e j d c' := by
  unfold teamOutput
  linarith

/-- The futurists' and Luddites' shared premise: better computers necessarily make an hour of
human work worth less. -/
def replacementNecessary : Prop :=
  ∀ e j d c c' : ℝ, c < c' →
    teamOutput e (j + 1) d c' - teamOutput e j d c' ≤ teamOutput e (j + 1) d c - teamOutput e j d c

theorem replacement_not_necessary : ¬replacementNecessary := by
  intro h
  have h1 := h 1 1 1 0 1 one_pos
  have h2 := judgment_complement 1 1 1 0 1 one_pos
  linarith

/-- Computers become substitutes from 2100 on, if ever. -/
def substitutesAt (year : ℕ) : Prop := 2100 ≤ year

theorem horizon : (∀ y : ℕ, y < 2100 → ¬substitutesAt y) ∧ ∃ y, substitutesAt y :=
  ⟨fun _ hy h => absurd hy (not_lt.mpr h), ⟨2100, le_refl _⟩⟩

/-! ## Complementary businesses -/

theorem fraud_scale : (100 * 60 * 24 : ℕ) = 144000 ∧ (1000 * 60 * 24 : ℕ) = 1440000 := by
  norm_num

theorem fraud_vs_loss : (293 / 10 : ℚ) < 3 * 10 := by norm_num

/-- A fraud case: transactions to check, how many the analysts can review, whether the automatic
rules recognize the fraud, whether the computer's flagged list contains it, and how long that
list is. -/
structure FraudCase where
  volume : ℕ
  capacity : ℕ
  inRules : Prop
  inFlagged : Prop
  flaggedCount : ℕ

def humansAloneCatch (c : FraudCase) : Prop := c.volume ≤ c.capacity

def computerAloneCatch (c : FraudCase) : Prop := c.inRules

def hybridCatch (c : FraudCase) : Prop := c.inFlagged ∧ c.flaggedCount ≤ c.capacity

/-- Output from software `s` and human analysts `h` when both are needed. -/
def jointOutput (s h : ℝ) : ℝ := s * h

/-- As stated: because the software is useless without the people, the people matter more —
removing them loses more output than removing the software. -/
def humansMatterMore : Prop :=
  ∀ s h : ℝ, 0 < s → 0 < h → jointOutput s 0 = 0 →
    jointOutput s h - jointOutput 0 h < jointOutput s h - jointOutput s 0

theorem humans_more_refuted : ¬humansMatterMore := by
  intro hm
  have := hm 1 1 one_pos one_pos (by simp [jointOutput])
  simp [jointOutput] at this

/-- What the evidence supports: each input is necessary. -/
def bothNecessary : Prop := ∀ s h : ℝ, jointOutput s 0 = 0 ∧ jointOutput 0 h = 0

theorem both_necessary : bothNecessary := fun s h => by simp [jointOutput]

/-! ## Machine learning and big data -/

/-- Quality of recommendations from `n` units of data: it rises forever, with shrinking gains. -/
def quality (n : ℝ) : ℝ := 1 - 1 / (n + 1)

/-- Value to the company: quality minus the cost of the data. -/
def dataValue (cost n : ℝ) : ℝ := quality n - cost * n

theorem ever_better (n m : ℝ) (hn : 0 ≤ n) (h : n < m) : quality n < quality m := by
  unfold quality
  have h1 : 0 < n + 1 := by linarith
  have h2 : 1 / (m + 1) < 1 / (n + 1) := one_div_lt_one_div_of_lt h1 (by linarith)
  linarith

theorem not_always_more_value : dataValue (1 / 10) 100 < dataValue (1 / 10) 10 := by
  unfold dataValue quality
  norm_num

/-! ## Ever-smarter computers -/

theorem strong_ai_still_trades : (1 : ℝ) < 100 ∧ (1 : ℝ) < 10 ∧ gainsExist ⟨100, 10, 1, 1⟩ :=
  ⟨by norm_num, by norm_num,
    comparative_advantage _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- How confident one is in each of two forecasts: some development in computing (0), and
strong AI arriving soon (1). -/
theorem unknowns_and_forecast :
    ∃ conf : Fin 2 → ℝ, (0 < conf 0 ∧ conf 0 < 1) ∧ conf 1 ≤ 1 / 100 :=
  ⟨![1 / 2, 1 / 100], by norm_num, by norm_num⟩

/-- A policy: does it build new computers at all, and does it build the ones that would
replace people? -/
structure Policy where
  buildsAny : Prop
  buildsReplacers : Prop

/-- Luddites: stop building new technology. Futurists: build the replacers. -/
def luddite (p : Policy) : Prop := ¬p.buildsAny

def futurist (p : Policy) : Prop := p.buildsReplacers

theorem exclusive_not_exhaustive :
    (∀ p : Policy, (p.buildsReplacers → p.buildsAny) → ¬(luddite p ∧ futurist p)) ∧
      ∃ p : Policy, (p.buildsReplacers → p.buildsAny) ∧ ¬luddite p ∧ ¬futurist p :=
  ⟨fun _ hrep ⟨hl, hf⟩ => hl (hrep hf),
    ⟨⟨True, False⟩, fun h => absurd h id, fun h => h trivial, id⟩⟩

/-! ## One model for the whole chapter -/

/-- The computer is agent A (data 100, judgment 1); the human is agent B (data 1, judgment 10). -/
def ch12Model : Prop :=
  ∃ (p : Producers) (c : FraudCase),
    p.b1 < p.a1 ∧ p.a2 < p.b2 ∧ gainsExist p ∧
    ¬humansAloneCatch c ∧ ¬computerAloneCatch c ∧ hybridCatch c ∧
    (∀ n q S : ℝ, price (n + 0) q S = price n q S) ∧ ¬replacementNecessary ∧
    (∀ y : ℕ, y < 2100 → ¬substitutesAt y) ∧ quality 1 < quality 2 ∧ bothNecessary

theorem ch12_consistent : ch12Model :=
  ⟨⟨100, 1, 1, 10⟩, ⟨1000, 10, False, True, 10⟩, by norm_num, by norm_num,
    comparative_advantage _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    by simp [humansAloneCatch], by simp [computerAloneCatch], ⟨trivial, le_refl _⟩,
    demand_side.2, replacement_not_necessary, horizon.1,
    ever_better 1 2 (by norm_num) (by norm_num), both_necessary⟩

/-! ## The ledger -/

open ZeroToLean in
def ledger : List Claim := [
  { id := "ch12.it-is-technology", chapter := .ch 12, section_ := "Man and Machine",
    text := "As mature industries stagnate, information technology has advanced so fast that it now stands for 'technology' itself.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch12.smartphones", chapter := .ch 12, section_ := "Man and Machine",
    text := "Over 1.5 billion people carry the world's knowledge in a pocket device; each smartphone has thousands of times the processing power of the computers that guided astronauts to the moon, and Moore's law promises more.",
    kind := .empirical, reading := "Figures taken as reported; recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch12.computers-outperform", chapter := .ch 12, section_ := "Man and Machine",
    text := "Computers already beat people at tasks once thought distinctly human: Deep Blue beat Kasparov in 1997, Watson beat Ken Jennings in 2011, and Google's self-driving cars are on California roads.",
    kind := .empirical, reading := "Historical record; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch12.replacement-voices", chapter := .ch 12, section_ := "Man and Machine",
    text := "Some ask whether people will have anything left to do in 30 years: Andreessen says software is eating the world, Kessler says productivity comes from getting rid of people, and Forbes asks if a machine will replace you.",
    kind := .empirical, reading := "Reported views; recorded as given.",
    prop := True, verdict := .premise },
  { id := "ch12.replacement-premise-wrong", chapter := .ch 12, section_ := "Man and Machine",
    text := "Futurists and Luddites share the premise that better computers will necessarily replace human workers, and that premise is wrong.",
    kind := .argument,
    reading := "'Necessarily' read as: in every model of production, more computers make an hour of human work worth less. A model is exhibited where they make it worth more, which is all 'not necessarily' needs.",
    prop := ¬replacementNecessary,
    verdict := .witnessed replacement_not_necessary,
    note := "Valid against 'necessarily'. It shows replacement is not forced, not that complementarity is what will happen; that needs the chapter's empirical premises." },
  { id := "ch12.complements-not-substitutes", chapter := .ch 12, section_ := "Man and Machine",
    text := "Computers are complements for humans, not substitutes.",
    kind := .argument,
    reading := "Read literally (computers never substitute for people at any task), this clashes with the book's own examples (chess, Jeopardy!, driving) and its phrase 'substitution projects'. Read as a claim about human labor overall: computers can take over a task (data work) while making human work as a whole (judgment) more valuable. A production model is exhibited in which both hold.",
    prop := (∀ e j d c : ℝ, e ≠ 0 → teamOutput e j (d - 1 / e) (c + 1) = teamOutput e j d c) ∧
      ∀ e j d c c' : ℝ, c < c' →
        teamOutput e (j + 1) d c - teamOutput e j d c < teamOutput e (j + 1) d c' - teamOutput e j d c',
    verdict := .witnessed ⟨fun e j d c he => task_substitution e j d c he,
      fun e j d c c' h => judgment_complement e j d c c' h⟩,
    note := "Reconciled: in one model computers replace human hours of data work one for one and also raise the value of each hour of human judgment. The slogan is true of labor overall, not of every task." },
  { id := "ch12.empower-not-obsolete", chapter := .ch 12, section_ := "Man and Machine",
    text := "The most valuable businesses of coming decades will be built by entrepreneurs who seek to empower people rather than make them obsolete.",
    kind := .normative, reading := "A forecast; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch12.fear-of-substitutes", chapter := .ch 12, section_ := "Substitution vs. Complementarity",
    text := "Fifteen years ago American workers feared cheaper Mexican substitutes, reasonably, since people can substitute for each other; now people hear Ross Perot's 'giant sucking sound' coming from Texas server farms.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "Perot's line dates from the 1992 campaign, about 22 years before 2014. 'Fifteen years ago' fits the worry under NAFTA in the late 1990s rather than Perot's warning itself, so it is not counted as an error." },
  { id := "ch12.compete-for-neither", chapter := .ch 12, section_ := "Substitution vs. Complementarity",
    text := "Fearing technology as a replay of globalization is a mistake: people compete for jobs and for resources, and computers compete for neither.",
    kind := .argument,
    reading := "Jobs: the pay a task commands is the lower of the human's cost and the rival's. As stated, a computer that can do the task for less leaves the human's pay unchanged.",
    prop := computersNeverCutPay,
    verdict := .repaired sameSupplyMechanismDemandDiffers never_cut_refuted same_supply_mechanism,
    flaw := some .equivocation,
    note := "'Compete' is true in the sense that computers want nothing, which settles the resource side. For jobs, the fear is about the market sense: a machine that does a repetitive task for nominal electricity pulls that task's pay down just as cheap foreign labor did, which is the book's own explanation for trade's mixed results. The supply-side case has to rest on comparative advantage instead, and that argument applies to trade between people too." },
  { id := "ch12.comparative-advantage", chapter := .ch 12, section_ := "Globalization Means Substitution",
    text := "Free trade theory: since everyone has a relative strength at some job, the economy maximizes wealth when people specialize by their advantages and trade.",
    kind := .argument,
    reading := "Two agents, two tasks, output per hour a1, a2 (A) and b1, b2 (B), all positive. If A's ratio of task 1 to task 2 is higher than B's, shifting A toward task 1 and B toward task 2 raises both outputs, whether or not A is better at both.",
    prop := ∀ p : Producers, 0 < p.a1 → 0 < p.a2 → 0 < p.b1 → 0 < p.b2 →
      p.a2 * p.b1 < p.a1 * p.b2 → gainsExist p,
    verdict := .proved comparative_advantage,
    note := "Ricardo's result, proved. It needs only different ratios, not different absolute skill." },
  { id := "ch12.gains-scale-with-gap", chapter := .ch 12, section_ := "Globalization Means Substitution",
    text := "Gains from trade are greatest when the difference in comparative advantage is large.",
    kind := .argument,
    reading := "B moves ε hours to task 2 and A covers task 1 so its output stays fixed. The extra task-2 output is ε times b1 times the gap between B's ratio (b2/b1) and A's (a2/a1).",
    prop := ∀ (p : Producers) (ε : ℝ), p.a1 ≠ 0 → p.b1 ≠ 0 →
      gainAtFixedTask1 p ε = ε * p.b1 * (p.b2 / p.b1 - p.a2 / p.a1),
    verdict := .proved gain_is_ratio_gap,
    note := "Correct: the gain is proportional to the gap in ratios." },
  { id := "ch12.trade-mixed", chapter := .ch 12, section_ := "Globalization Means Substitution",
    text := "In practice it is not clear how well free trade has worked for many workers, because the world's supply of workers willing to do repetitive tasks for very low wages is enormous.",
    kind := .empirical, reading := "Recorded as an assumption; used in ch12.compete-for-neither.",
    prop := True, verdict := .premise },
  { id := "ch12.demand-competition", chapter := .ch 12, section_ := "Globalization Means Substitution",
    text := "People also compete for the same resources: American consumers got cheap goods from China but paid more for gasoline wanted by new Chinese drivers; everyone needs food and shelter.",
    kind := .argument,
    reading := "A good in fixed supply S, each buyer wanting q > 0 units: price is proportional to the number of buyers, so one more buyer raises it.",
    prop := ∀ n q S : ℝ, 0 < q → 0 < S → price n q S < price (n + 1) q S,
    verdict := .proved more_buyers_higher_price },
  { id := "ch12.desires-converge", chapter := .ch 12, section_ := "Globalization Means Substitution",
    text := "Desire goes beyond subsistence as globalization goes on: Chinese peasants with enough calories now want pork, and oligarchs everywhere want the same champagne.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch12.different-strengths", chapter := .ch 12, section_ := "Technology Means Complementarity",
    text := "Computers differ from people far more than any two people differ: people have intentionality and judgment but handle big data poorly; computers process data well but struggle with basic judgments.",
    kind := .empirical, reading := "A description of skill profiles; recorded as an assumption and used in ch12.categorically-different.",
    prop := True, verdict := .premise },
  { id := "ch12.cat-figure", chapter := .ch 12, section_ := "Technology Means Complementarity",
    text := "In 2012 a Google supercomputer with 16,000 CPUs scanned 10 million YouTube thumbnails and learned to identify a cat with 75% accuracy; an average four-year-old does it flawlessly.",
    kind := .numeric,
    reading := "Printed figures with nothing to recompute. 'Flawlessly' read as 100%, so the computer errs on one image in four and the child on none.",
    prop := True, verdict := .premise,
    note := "The published study (a source outside the book) reported about 74.8%, so 75% is a fair rounding." },
  { id := "ch12.categorically-different", chapter := .ch 12, section_ := "Technology Means Complementarity",
    text := "When a cheap laptop beats top mathematicians at some tasks but a 16,000-CPU supercomputer cannot beat a child at others, humans and computers are not more or less powerful than each other but categorically different.",
    kind := .argument,
    reading := "Computer better at task 1 (c1 > h1), human better at task 2 (h2 > c2). Then neither dominates, the productivity ratios differ, and Ricardo's gains exist.",
    prop := ∀ h1 h2 c1 c2 : ℝ, 0 < h1 → 0 < c2 → h1 < c1 → c2 < h2 → gainsExist ⟨c1, c2, h1, h2⟩,
    verdict := .proved neither_dominates_gains },
  { id := "ch12.difference-means-gains", chapter := .ch 12, section_ := "Technology Means Complementarity",
    text := "The stark differences between man and machine mean that gains from working with computers are much higher than gains from trade with other people.",
    kind := .argument,
    reading := "Two readings of 'different'. As a difference in ratios (what each is relatively good at), the gain grows with it. As a difference in power (better at everything by the same factor, so the ratios are equal), there is no gain at all, however large the factor.",
    prop := (∀ (p : Producers) (ε : ℝ), p.a1 ≠ 0 → p.b1 ≠ 0 →
        gainAtFixedTask1 p ε = ε * p.b1 * (p.b2 / p.b1 - p.a2 / p.a1)) ∧
      ∀ p : Producers, 0 < p.a1 → 0 < p.a2 → p.a2 * p.b1 = p.a1 * p.b2 → ¬gainsExist p,
    verdict := .proved ⟨gain_is_ratio_gap, no_gains_equal_ratios⟩,
    note := "Valid on the ratio reading, which the book signals with 'not just more or less powerful, categorically different'. One caution: Ricardo assumes each side has limited time, while computers can be copied; the production-complement model (ch12.complements-not-substitutes) fits that case better." },
  { id := "ch12.tools-not-rivals", chapter := .ch 12, section_ := "Technology Means Complementarity",
    text := "We do not trade with computers any more than with livestock or lamps: computers are tools, not rivals.",
    kind := .definition,
    reading := "Recorded as an assumption. It sits awkwardly with the trade framing of the previous paragraph, but the Ricardian arithmetic applies to splitting tasks between human and tool whoever keeps the gains.",
    prop := True, verdict := .premise },
  { id := "ch12.no-resource-competition", chapter := .ch 12, section_ := "Technology Means Complementarity",
    text := "On the demand side, computers want no luxury food or seaside villas, only a nominal amount of electricity they are not smart enough to want; we get a hyperspecialized trading partner without competing with it for resources.",
    kind := .argument,
    reading := "Recorded as an assumption: computers add no buyers of consumer goods ('nominal' electricity treated as zero). Granted that, adding computers leaves those prices where they were, while adding people raises them (ch12.demand-competition); the step is immediate.",
    prop := True, verdict := .premise,
    note := "With electricity treated as negligible, this half of the contrast with globalization holds." },
  { id := "ch12.one-way-to-escape", chapter := .ch 12, section_ := "Technology Means Complementarity",
    text := "Properly understood, technology is the one way to escape competition in a globalizing world.",
    kind := .argument,
    reading := "Recorded as an assumption. Progress is either copying (globalization) or making something new (technology), and copying faces competition; then whatever escapes competition is new, which holds by these definitions.",
    prop := True, verdict := .premise,
    note := "True by definition: 'technology' here means any new way of doing things. On a narrow reading (computers), other routes the book names elsewhere, such as brand and network effects, would count against 'the one way'." },
  { id := "ch12.more-powerful-still-complements", chapter := .ch 12, section_ := "Technology Means Complementarity",
    text := "As computers grow more and more powerful, they will be complements to humans, not substitutes; yet later the book calls replacement by computers a worry for the 22nd century.",
    kind := .argument,
    reading := "'More and more powerful, never substitutes' would clash with 'replacement may come in the 22nd century'. Read the first as limited to the decades ahead. A timeline is exhibited with no substitution before 2100 and substitution after.",
    prop := ∃ subst : ℕ → Prop, (∀ y : ℕ, y < 2100 → ¬subst y) ∧ ∃ y, subst y,
    verdict := .witnessed ⟨substitutesAt, horizon⟩,
    note := "Reconciled with a time limit: no substitution before 2100, possible after. The text states no such limit where it makes the first claim." },
  { id := "ch12.fraud-scale", chapter := .ch 12, section_ := "Complementary Businesses",
    text := "In mid-2000 PayPal was losing over $10 million a month to credit card fraud and processing hundreds or thousands of transactions a minute, too many for any human team to review.",
    kind := .numeric,
    reading := "Daily volume implied by the printed 100 and 1,000 transactions a minute, to test 'no team could work that fast'.",
    prop := (100 * 60 * 24 : ℕ) = 144000 ∧ (1000 * 60 * 24 : ℕ) = 1440000,
    verdict := .computed fraud_scale,
    note := "That is 144,000 to 1.44 million transactions a day. At one minute per review, 100 to 1,000 analysts would have to work at once, around the clock. 'No team could' is best read as 'no team of practical size or cost'." },
  { id := "ch12.automation-evaded", chapter := .ch 12, section_ := "Complementary Businesses",
    text := "PayPal's mathematicians studied the fraud and wrote software to cancel bogus transactions automatically, but within an hour or two the thieves changed tactics; the software could not adapt to an adaptive enemy.",
    kind := .argument,
    reading := "Recorded as an assumption: PayPal's account of what happened. Read as a fixed detector that flags a set of fraud patterns, it says the set always missed some pattern the fraudsters could move to; once that is granted, evasion is immediate.",
    prop := True, verdict := .premise },
  { id := "ch12.igor-hybrid", chapter := .ch 12, section_ := "Complementary Businesses",
    text := "The fraudsters' evasions fooled the algorithms but not the human analysts, so PayPal built Igor: the computer flags the most suspicious transactions and humans make the final call. Together they do better than either alone.",
    kind := .argument,
    reading := "An empirical report of what worked at PayPal; recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "An empirical report that the hybrid worked at PayPal. Why flagging survived the fraudsters' adaptation when automatic cancellation did not is implied rather than argued, which deserves a note but is not a logical flaw." },
  { id := "ch12.igor-profit", chapter := .ch 12, section_ := "Complementary Businesses",
    text := "Thanks to Igor, PayPal made its first quarterly profit in the first quarter of 2002, against a quarterly loss of $29.3 million a year earlier.",
    kind := .numeric,
    reading := "Compares the mid-2000 fraud rate (over $10 million a month, so over $30 million a quarter) with the $29.3 million quarterly loss.",
    prop := (293 / 10 : ℚ) < 3 * 10,
    verdict := .computed fraud_vs_loss,
    note := "The figures fit: fraud at the mid-2000 rate was larger than the whole quarterly loss, so cutting it could account for the swing. They do not rule out other causes, such as revenue growth." },
  { id := "ch12.fbi-sherlock", chapter := .ch 12, section_ := "Complementary Businesses",
    text := "The FBI asked to use Igor to detect financial crime, and Max Levchin could boast that he was the Sherlock Holmes of the Internet Underground.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch12.symbiosis-enabled", chapter := .ch 12, section_ := "Complementary Businesses",
    text := "Man-machine symbiosis kept PayPal in business, which let hundreds of thousands of small businesses take payments online; none of it would have been possible without it.",
    kind := .empirical, reading := "Includes a counterfactual; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch12.palantir-founding", chapter := .ch 12, section_ := "Complementary Businesses",
    text := "After the 2002 sale, Thiel pitched Alex Karp and Stephen Cohen on using PayPal's hybrid approach against terrorist networks and fraud; Palantir was founded in 2004, is on track for $1 billion in sales in 2014, and was called the 'killer app' for its rumored role in finding Osama bin Laden.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "Chapter 11 calls Karp a 'law school classmate' and this chapter a 'Stanford classmate'; both hold if the law school was Stanford's, so there is no conflict." },
  { id := "ch12.cia-nsa", chapter := .ch 12, section_ := "Complementary Businesses",
    text := "Neither human intelligence alone nor computers alone will keep us safe: the CIA favors humans and drowns in noise; the NSA favors computers, which cannot decide who is plotting. Palantir has software flag activity for trained analysts.",
    kind := .empirical, reading := "Recorded as an assumption; the same structure as ch12.igor-hybrid.",
    prop := True, verdict := .premise },
  { id := "ch12.palantir-results", chapter := .ch 12, section_ := "Complementary Businesses",
    text := "Analysts using Palantir have predicted IED sites in Afghanistan, prosecuted insider trading, taken down the largest child pornography ring, helped the CDC with outbreaks, and saved banks and government hundreds of millions a year in fraud.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch12.humans-more-important", chapter := .ch 12, section_ := "Complementary Businesses",
    text := "Advanced software made this possible, but the human analysts and professionals were even more important, since without them the software would have been useless.",
    kind := .argument,
    reading := "Output is software times people, so both are needed. Importance is measured as output lost when an input is removed. As stated: since removing people leaves nothing, removing people loses more than removing the software.",
    prop := humansMatterMore,
    verdict := .repaired bothNecessary humans_more_refuted both_necessary,
    flaw := some .nonSequitur,
    note := "The reason given (useless without people) is equally true of the software, which the book's own complementarity thesis says is also needed. Necessity supports 'both are needed'; ranking the people higher needs another measure, such as which is harder to replace." },
  { id := "ch12.professionals-combine", chapter := .ch 12, section_ := "Complementary Businesses",
    text := "Lawyers, doctors and teachers must combine expertise with communication fitted to each audience; computers may do some of these tasks but cannot combine them, so better technology will let professionals do more, not replace them.",
    kind := .argument,
    reading := "Recorded as an assumption. A job is a set of tasks, all required; if a computer cannot do one of them (combining the rest), it cannot do the job. The premise that computers cannot do the combining is the claim's content, and the rest follows at once.",
    prop := True, verdict := .premise,
    note := "The premise that computers cannot combine the tasks carries the argument and is empirical." },
  { id := "ch12.linkedin", chapter := .ch 12, section_ := "Complementary Businesses",
    text := "LinkedIn did not try to replace recruiters, whose work is part detective and part sales, but changed how they work; over 97% of recruiters now use it, and had it tried to replace them it would have no business today.",
    kind := .empirical, reading := "Figures taken as reported; the last part is counterfactual. Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch12.trained-to-replace", chapter := .ch 12, section_ := "The Ideology of Computer Science",
    text := "People miss complementarity because of schooling: academics publish within narrow disciplines, which for computer scientists means breaking human abilities into tasks computers can conquer one by one.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch12.ml-vs-big-data", chapter := .ch 12, section_ := "The Ideology of Computer Science",
    text := "Feed Netflix's and Amazon's algorithms more data and their recommendations keep getting better; yet companies are wrong to think more data always creates more value.",
    kind := .argument,
    reading := "These look opposed. A model is exhibited: quality from n units of data is 1 - 1/(n + 1), which always rises; value is quality minus the cost of the data, which can fall.",
    prop := (∀ n m : ℝ, 0 ≤ n → n < m → quality n < quality m) ∧ dataValue (1 / 10) 100 < dataValue (1 / 10) 10,
    verdict := .witnessed ⟨ever_better, not_always_more_value⟩,
    note := "Reconciled: recommendations can improve with every unit of data while the value of more data falls, because the gains shrink and the costs do not." },
  { id := "ch12.translate", chapter := .ch 12, section_ := "The Ideology of Computer Science",
    text := "Google Translate gives rough but serviceable translations among 80 languages by statistical patterns in a huge body of text, not by understanding language.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch12.big-data-dumb", chapter := .ch 12, section_ := "The Ideology of Computer Science",
    text := "Big data is usually dumb data: computers find patterns but cannot compare patterns across sources or interpret complex behavior, so actionable insight comes only from a human analyst or from general AI that exists only in science fiction.",
    kind := .empirical, reading := "'Insight' read as comparing patterns across sources and interpreting behavior, as the book says. Recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "Testable as stated: a machine that compares patterns across sources would count against it. Machine-made recommendations do not, since the book classes them as patterns, not insight." },
  { id := "ch12.exoticize", chapter := .ch 12, section_ := "The Ideology of Computer Science",
    text := "We are enchanted by big data because we exoticize technology: small feats by computers alone impress us, while big achievements of complementarity seem less uncanny because humans are involved.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch12.ask-how-computers-help", chapter := .ch 12, section_ := "The Ideology of Computer Science",
    text := "The most valuable future companies will not ask which problems computers alone can solve, but how computers can help humans solve hard problems.",
    kind := .normative, reading := "A forecast; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch12.unknowns-and-forecast", chapter := .ch 12, section_ := "Ever-Smarter Computers: Friend or Foe?",
    text := "The future of computing is necessarily full of unknowns; even if strong AI is possible, it will not happen soon, and replacement by computers is a worry for the 22nd century.",
    kind := .argument,
    reading := "'Full of unknowns' and a confident date look opposed. A model of confidence in forecasts is exhibited: some development uncertain, strong AI soon given a low probability.",
    prop := ∃ conf : Fin 2 → ℝ, (0 < conf 0 ∧ conf 0 < 1) ∧ conf 1 ≤ 1 / 100,
    verdict := .witnessed unknowns_and_forecast,
    note := "Reconciled: much can be unknown while one forecast is held with confidence. The book gives no argument for the 22nd-century date, though, and strong AI is the development it otherwise treats as most uncertain." },
  { id := "ch12.strong-ai", chapter := .ch 12, section_ := "Ever-Smarter Computers: Friend or Foe?",
    text := "The logical endpoint of substitutionist thinking is 'strong AI': computers that eclipse humans on every important dimension.",
    kind := .definition,
    reading := "Eclipsing on every dimension is absolute advantage in every task. By the chapter's own Ricardian logic, that alone does not end gains from trade. A case is exhibited: an AI 100 times better at task 1 and 10 times better at task 2 still gains from leaving task 2 to people.",
    prop := (1 : ℝ) < 100 ∧ (1 : ℝ) < 10 ∧ gainsExist ⟨100, 10, 1, 1⟩,
    verdict := .witnessed strong_ai_still_trades,
    note := "So strong AI would replace people only if its advantage were the same across all tasks or if it competed for resources (the demand side). The book's lottery image leaves open which; its own framework offers a reassurance it does not use." },
  { id := "ch12.cosmic-lottery", chapter := .ch 12, section_ := "Ever-Smarter Computers: Friend or Foe?",
    text := "Strong AI would bring chance back: like a cosmic lottery ticket, winning gives utopia and losing gives Skynet; Luddites fear it and even futurists are uneasy.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch12.luddites-futurists", chapter := .ch 12, section_ := "Ever-Smarter Computers: Friend or Foe?",
    text := "Luddites say we should not build computers that might replace people; crazed futurists say we should. The positions exclude each other but are not exhaustive: sane people can build a better world in between.",
    kind := .argument,
    reading := "A policy may build computers at all, and may build the replacing kind (which counts as building). Luddite: build nothing new (as the chapter's opening describes them). Futurist: build the replacers. Middle: build only the complementing kind. Exclusivity holds for every policy; a middle policy is exhibited.",
    prop := (∀ p : Policy, (p.buildsReplacers → p.buildsAny) → ¬(luddite p ∧ futurist p)) ∧
      ∃ p : Policy, (p.buildsReplacers → p.buildsAny) ∧ ¬luddite p ∧ ¬futurist p,
    verdict := .witnessed exclusive_not_exhaustive,
    note := "Holds on this reading. Read as 'we should build X' against 'we should not build X' in plain logic, the two would be contradictories and leave no middle; the middle appears once 'should' and 'should not' are read as contraries, or as here, as policies about different kinds of computers." },
  { id := "ch12.unimaginable", chapter := .ch 12, section_ := "Ever-Smarter Computers: Friend or Foe?",
    text := "As we find new uses for computers, they will not only do better what people already do but help us do what was previously unimaginable.",
    kind := .normative, reading := "A forecast; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch12.consistent", chapter := .ch 12, section_ := "Man and Machine",
    text := "The premises the chapter's arguments use hold together in one model.",
    kind := .framework,
    reading := "One model is exhibited: a computer (data 100, judgment 1) and a human (data 1, judgment 10) with gains from working together; a fraud case where only the hybrid works; computers adding no demand for goods; complementary production; no substitution before 2100; recommendations improving with data; software and people both needed.",
    prop := ch12Model,
    verdict := .witnessed ch12_consistent }
]

end

end ZeroToLean.Ch12
