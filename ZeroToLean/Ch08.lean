import Mathlib
import ZeroToLean.Core

/-!
# Chapter 8: Secrets

Concepts: conventions, secrets and mysteries; Kaczynski's trichotomy of the easy, the hard
and the impossible; four social trends that stopped people looking for secrets
(incrementalism, risk aversion, complacency, flatness); a world without secrets (justice,
efficient markets, Hewlett-Packard); the case for secrets (Wiles and Fermat, "effective
truth", Airbnb and Uber); secrets of nature and secrets about people; where to look; whom
to tell.

The chapter's key word, *secret*, has two features that the book often treats as one: how
much effort it takes to reach an idea, and how few people believe it. We model both.
-/

namespace ZeroToLean.Ch08

/-! ## Ideas: conventions, secrets, mysteries -/

/-- An idea or goal, as the chapter uses the word. -/
structure Idea where
  /-- The idea is true. -/
  holds : Prop
  important : Prop
  /-- Some finite effort reaches it. -/
  doable : Prop
  /-- Effort needed to reach it from what is known now. -/
  effort : ℝ
  /-- Share of people who believe it now (0 to 1). -/
  believers : ℝ

/-- Effort at most `m` counts as "minimal effort". -/
def easy (m : ℝ) (i : Idea) : Prop := i.doable ∧ i.effort ≤ m

def hard (m : ℝ) (i : Idea) : Prop := i.doable ∧ m < i.effort

def impossible (i : Idea) : Prop := ¬i.doable

/-- A convention: at least the share `few` believes it. -/
def convention (few : ℝ) (i : Idea) : Prop := few ≤ i.believers

/-- A secret: an important truth that some effort reaches, believed by less than `few`. -/
def secret (few : ℝ) (i : Idea) : Prop := i.holds ∧ i.important ∧ i.doable ∧ i.believers < few

/-- Knowing a truth gives an edge only if few others believe it. -/
def hasEdge (few : ℝ) (i : Idea) : Prop := i.holds ∧ i.believers < few

theorem secret_exists : ∃ i : Idea, secret (1 / 10) i :=
  ⟨⟨True, True, True, 5, 0⟩, trivial, trivial, trivial, by norm_num⟩

theorem convention_no_edge (few : ℝ) (i : Idea) (h : convention few i) : ¬hasEdge few i :=
  fun ⟨_, hb⟩ => absurd h (not_le.mpr hb)

/-- Kaczynski's trichotomy is a partition: every idea is exactly one of easy, hard,
impossible. -/
theorem effortTrichotomy (m : ℝ) (i : Idea) :
    (easy m i ∨ hard m i ∨ impossible i) ∧ ¬(easy m i ∧ hard m i) ∧
      ¬(easy m i ∧ impossible i) ∧ ¬(hard m i ∧ impossible i) := by
  unfold easy hard impossible
  have h1 := le_or_gt i.effort m
  have h2 : ¬(i.effort ≤ m ∧ m < i.effort) := fun ⟨a, b⟩ => absurd a (not_le.mpr b)
  tauto

/-- One truth at two dates: hard and believed by no one, then easy and taught to all. -/
def pythagoras (t : ℕ) : Idea :=
  ⟨True, True, True, if t = 0 then 100 else 0, if t = 0 then 0 else 1⟩

theorem pythagoras_secret_then_convention :
    secret (1 / 10) (pythagoras 0) ∧ hard 1 (pythagoras 0) ∧
      convention (1 / 10) (pythagoras 1) ∧ easy 1 (pythagoras 1) := by
  norm_num [secret, hard, convention, easy, pythagoras]

/-! ## The contrarian question -/

/-- A good answer to "what important truth do very few people agree with you on?" -/
def goodAnswer (few : ℝ) (W : Set Idea) : Prop :=
  ∃ i ∈ W, i.holds ∧ i.important ∧ i.doable ∧ i.believers < few

def noSecrets (few : ℝ) (W : Set Idea) : Prop := ∀ i ∈ W, ¬secret few i

theorem contrarian_needs_secrets (few : ℝ) (W : Set Idea) :
    noSecrets few W → ¬goodAnswer few W :=
  fun h ⟨i, hi, hh, him, hd, hb⟩ => h i hi ⟨hh, him, hd, hb⟩

/-! ## Hard against impossible -/

/-- Reached with a budget of effort `b`. -/
def reached (b : ℝ) (i : Idea) : Prop := i.doable ∧ i.effort ≤ b

theorem hard_vs_impossible (m : ℝ) (i : Idea) :
    (hard m i → ∃ b, reached b i) ∧ (impossible i → ∀ b, ¬reached b i) :=
  ⟨fun h => ⟨i.effort, h.1, le_refl _⟩, fun h _ hr => h hr.1⟩

/-- After any amount `E` of failed effort, a hard idea and an impossible one leave the same
record. -/
theorem failure_cannot_tell (m E : ℝ) :
    ∃ i j : Idea, hard m i ∧ impossible j ∧ ¬reached E i ∧ ¬reached E j := by
  refine ⟨⟨True, True, True, max m E + 1, 0⟩, ⟨True, True, False, 0, 0⟩, ⟨trivial, ?_⟩, id,
    ?_, fun h => h.1⟩
  · show m < max m E + 1
    have := le_max_left m E
    linarith
  · rintro ⟨_, h⟩
    change max m E + 1 ≤ E at h
    have := le_max_right m E
    linarith

/-! ## "What valuable company is nobody building?" -/

structure Opportunity where
  valuable : Prop
  doable : Prop
  /-- Someone is building it. -/
  built : Prop
  /-- Share of people who know it is there. -/
  knownBy : ℝ

/-- As worded: every valuable, doable company nobody is building is known to few. -/
def everyCorrectAnswerIsSecret : Prop :=
  ∀ (few : ℝ) (o : Opportunity), 0 < few → o.valuable → o.doable → ¬o.built → o.knownBy < few

theorem everyCorrectAnswer_refuted : ¬everyCorrectAnswerIsSecret := by
  intro h
  have := h (1 / 2) ⟨True, True, False, 1⟩ (by norm_num) trivial trivial id
  norm_num at this

/-- With the missing premise: a valuable, doable company that many know about gets built. -/
def everyCorrectAnswerIsSecretIfKnownGetsBuilt : Prop :=
  ∀ (few : ℝ) (o : Opportunity), (o.valuable → o.doable → few ≤ o.knownBy → o.built) →
    o.valuable → o.doable → ¬o.built → o.knownBy < few

theorem everyCorrectAnswer_repaired : everyCorrectAnswerIsSecretIfKnownGetsBuilt :=
  fun _ _ hb hv hd hn => not_le.mp fun hk => hn (hb hv hd hk)

theorem more_secrets_more_companies (p : ℝ) (hp : 0 ≤ p) : Monotone (fun n : ℕ => p * n) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hp

/-! ## Do the three kinds of knowledge line up with the three kinds of effort?

The book maps conventions to the easy, secrets to the hard and mysteries to the impossible.
Belief and effort are separate features, so the mapping leaves out the cell "easy but
believed by few". -/

/-- As worded, with the threshold `m` for "minimal effort" fixed: whatever is a secret
(unknown but doable) is hard. -/
def unknownMeansHard (m : ℝ) : Prop := ∀ (few : ℝ) (i : Idea), secret few i → hard m i

/-- For any fixed threshold, a secret that takes no more than `m` breaks the mapping. -/
theorem unknownMeansHard_refuted (m : ℝ) : ¬unknownMeansHard m := by
  intro h
  have := (h (1 / 10) ⟨True, True, True, m, 0⟩ ⟨trivial, trivial, trivial, by norm_num⟩).2
  exact lt_irrefl m this

/-- With the bridge premise "every easy idea is already widely believed". -/
def unknownMeansHardIfEasyIsKnown : Prop :=
  ∀ (m few : ℝ) (i : Idea), (easy m i → convention few i) → secret few i → hard m i

theorem unknownMeansHard_repaired : unknownMeansHardIfEasyIsKnown := by
  intro m few i hbridge ⟨_, _, hd, hb⟩
  exact ⟨hd, lt_of_not_ge fun hle => absurd (hbridge ⟨hd, hle⟩) (not_le.mpr hb)⟩

/-! ## Kaczynski -/

/-- A goal as Kaczynski's happiness condition sees it. -/
structure Goal where
  doable : Prop
  /-- Somebody has already done it. -/
  solvedByWorld : Prop
  /-- Effort this person would need. -/
  personalEffort : ℝ

/-- Kaczynski's condition for happiness: some pursued goal needs serious effort and is
attained. -/
def kHappy (m : ℝ) (goals : Set Goal) (attained : Goal → Prop) : Prop :=
  ∃ g ∈ goals, g.doable ∧ m < g.personalEffort ∧ attained g

theorem kHappy_satisfiable : ∃ (goals : Set Goal) (attained : Goal → Prop), kHappy 1 goals attained :=
  ⟨{⟨True, True, 5⟩}, fun _ => True, ⟨True, True, 5⟩, Set.mem_singleton _, trivial,
    by norm_num, trivial⟩

/-- Kaczynski's step as reported: if every goal is already solved by someone or cannot be
done, then no goal needs serious effort from me. -/
def kaczynskiStep : Prop :=
  ∀ (m : ℝ) (g : Goal), (g.solvedByWorld ∨ ¬g.doable) → ¬(g.doable ∧ m < g.personalEffort)

theorem kaczynskiStep_refuted : ¬kaczynskiStep := by
  intro h
  exact h 1 ⟨True, True, 5⟩ (Or.inl trivial) ⟨trivial, by norm_num⟩

def kaczynskiStepIfSolvedMeansEasy : Prop :=
  ∀ (m : ℝ) (g : Goal), (g.solvedByWorld → g.personalEffort ≤ m) →
    (g.solvedByWorld ∨ ¬g.doable) → ¬(g.doable ∧ m < g.personalEffort)

theorem kaczynskiStep_repaired : kaczynskiStepIfSolvedMeansEasy := by
  intro m g heasy hor ⟨hd, hlt⟩
  rcases hor with hs | hnd
  · exact absurd (heasy hs) (not_le.mpr hlt)
  · exact hnd hd

/-! ## Fundamentalism: no middle zone -/

/-- A fundamentalist worldview has no zone of hard truths. -/
def fundamentalist (m : ℝ) (W : Set Idea) : Prop := ∀ i ∈ W, ¬hard m i

theorem fundamentalist_iff (m : ℝ) (W : Set Idea) :
    fundamentalist m W ↔ ∀ i ∈ W, easy m i ∨ impossible i := by
  constructor
  · intro h i hi
    rcases (effortTrichotomy m i).1 with he | hh | hi'
    · exact Or.inl he
    · exact absurd hh (h i hi)
    · exact Or.inr hi'
  · intro h i hi hh
    rcases h i hi with he | hi'
    · exact (effortTrichotomy m i).2.1 ⟨he, hh⟩
    · exact (effortTrichotomy m i).2.2.2 ⟨hh, hi'⟩

/-- "No blank spaces on the map" and "one last frontier in the ocean depths": every place
on the map is explored, and some place off the map is not. -/
theorem map_and_frontier :
    ∃ (onMap explored : Bool → Prop), (∀ p, onMap p → explored p) ∧ ∃ p, ¬onMap p ∧ ¬explored p :=
  ⟨(· = true), (· = true), fun _ h => h, false, Bool.false_ne_true, Bool.false_ne_true⟩

/-! ## The four trends -/

inductive Trend
  | incrementalism
  | riskAversion
  | complacency
  | flatness
  deriving DecidableEq

def allTrends : List Trend := [.incrementalism, .riskAversion, .complacency, .flatness]

theorem four_trends : (∀ t : Trend, t ∈ allTrends) ∧ allTrends.Nodup ∧ allTrends.length = 4 :=
  ⟨fun t => by cases t <;> simp [allTrends], by decide, rfl⟩

/-- Incrementalism: the grade depends only on the tested score, and learning off the test
costs `c > 0`, so it lowers the student's net payoff. -/
theorem off_test_learning_unrewarded (grade : ℝ → ℝ → ℝ) (honly : ∀ s a b, grade s a = grade s b)
    (s extra c : ℝ) (hc : 0 < c) : grade s extra - c < grade s 0 := by
  rw [honly s extra 0]
  linarith

/-- Complacency: search pays `p * V - c`; rents pay `R` without search. -/
def searches (p V c R : ℝ) : Prop := R < p * V - c

/-- Someone who would not search at ability `p` and rents `R` still does not search with more
ability `p'` if the rents rise by at least the extra expected gain `(p' - p) * V`. -/
theorem rents_deter_the_able (p p' V c R R' : ℝ) (h : ¬searches p V c R)
    (hR : (p' - p) * V ≤ R' - R) : ¬searches p' V c R' := by
  simp only [searches, not_lt] at h ⊢
  rw [sub_mul] at hR
  linarith

/-- Flatness as an inference: if some able person exists, the secret has been found already.
`found` is true exactly when some able person looked. -/
def flatnessInference : Prop :=
  ∀ (Person : Type) (able looked : Person → Prop) (found : Prop),
    (found ↔ ∃ p, able p ∧ looked p) → (∃ p, able p) → found

theorem flatness_invalid : ¬flatnessInference := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) False
    ⟨False.elim, fun ⟨_, _, h⟩ => h⟩ ⟨(), trivial⟩

theorem flatness_self_fulfilling :
    ∀ (Person : Type) (able looked : Person → Prop) (found : Prop),
      (found ↔ ∃ p, able p ∧ looked p) → (∀ p, ¬looked p) → ¬found :=
  fun _ _ _ _ hf hnone h => by
    obtain ⟨p, _, hl⟩ := hf.mp h
    exact hnone p hl

theorem set_for_life :
    ∃ (believes isSet : Bool → Prop), (∀ s, isSet s → ¬believes s) ∧ (∃ s, isSet s) ∧
      ∃ s, believes s :=
  ⟨(· = false), (· = true),
    fun s (h1 : s = true) (h2 : s = false) => Bool.false_ne_true (h2.symm.trans h1),
    ⟨true, rfl⟩, ⟨false, rfl⟩⟩

/-! ## A world without secrets: justice -/

structure Practice where
  unjust : Prop
  persists : Prop
  /-- Share of people who see it as unjust. -/
  seenUnjust : ℝ

/-- The truth "this practice is unjust", as an idea. -/
def injusticeIdea (p : Practice) : Idea := ⟨p.unjust, True, True, 1, p.seenUnjust⟩

/-- A hidden injustice: an unjust practice that fewer than `few` see as unjust. -/
def hiddenInjustice (few : ℝ) (p : Practice) : Prop := p.unjust ∧ p.seenUnjust < few

theorem no_secrets_no_hidden_injustice (few : ℝ) (P : Set Practice)
    (h : noSecrets few (injusticeIdea '' P)) : ∀ p ∈ P, ¬hiddenInjustice few p :=
  fun _ hp ⟨hu, hs⟩ => h _ (Set.mem_image_of_mem _ hp) ⟨hu, trivial, trivial, hs⟩

/-- The book's premise for a democracy: an unjust practice persists only while most people
do not see it as unjust. -/
def democraticPersistence (P : Set Practice) : Prop :=
  ∀ p ∈ P, p.unjust → p.persists → p.seenUnjust < 1 / 2

theorem persisting_injustice_is_secret (P : Set Practice) (hD : democraticPersistence P) :
    ∀ p ∈ P, p.unjust → p.persists → secret (1 / 2) (injusticeIdea p) :=
  fun p hp hu hpe => ⟨hu, trivial, trivial, hD p hp hu hpe⟩

/-- With premise D, a world without secrets keeps no unjust practice. -/
theorem no_secrets_no_persisting_injustice (P : Set Practice) (hD : democraticPersistence P)
    (hns : noSecrets (1 / 2) (injusticeIdea '' P)) : ∀ p ∈ P, p.unjust → ¬p.persists :=
  fun p hp hu hpe =>
    hns _ (Set.mem_image_of_mem _ hp) (persisting_injustice_is_secret P hD p hp hu hpe)

/-! ## A world without secrets: efficient markets -/

/-- Strong efficiency: every price equals the asset's value. -/
def efficient {A : Type} (price value : A → ℝ) : Prop := ∀ a, price a = value a

def bubble {A : Type} (price value : A → ℝ) (a : A) : Prop := value a < price a

/-- The truth "asset `a` is mispriced", as an idea. -/
def mispricing {A : Type} (price value believers : A → ℝ) (a : A) : Idea :=
  ⟨price a ≠ value a, True, True, 1, believers a⟩

/-- Like the democratic premise: a mispricing lasts only while few see it. -/
def arbitraged {A : Type} (few : ℝ) (price value believers : A → ℝ) : Prop :=
  ∀ a, price a ≠ value a → believers a < few

theorem markets_and_secrets :
    (∀ (A : Type) (few : ℝ) (price value bel : A → ℝ), arbitraged few price value bel →
        (∀ a, ¬secret few (mispricing price value bel a)) → efficient price value) ∧
      ∀ (A : Type) (price value : A → ℝ) (a : A), bubble price value a → ¬efficient price value := by
  refine ⟨fun A few price value bel harb hns a => ?_, fun A price value a hb h => ?_⟩
  · by_contra hne
    exact hns a ⟨hne, trivial, trivial, harb a hne⟩
  · have := h a
    unfold bubble at hb
    linarith

/-! ## Hewlett-Packard -/

/-- HP's market value in billions of dollars, as printed. -/
def hp1990 : ℝ := 9
def hp2000 : ℝ := 135
def hp2005 : ℝ := 70
def hp2012 : ℝ := 23

/-- US CPI-U annual averages (BLS), an outside source: 1990, 2000, 2012. -/
def cpi1990 : ℝ := 130.7
def cpi2000 : ℝ := 172.2
def cpi2012 : ℝ := 229.594

theorem hp_half :
    (45 / 100 : ℝ) ≤ hp2005 / hp2000 ∧ hp2005 / hp2000 ≤ 55 / 100 ∧ (2005 : ℤ) - 2000 = 5 := by
  norm_num [hp2005, hp2000]

theorem hp_inflation :
    145 / 100 * (hp1990 * (cpi2012 / cpi1990)) < hp2012 ∧
      hp2012 < 146 / 100 * (hp1990 * (cpi2012 / cpi1990)) ∧
      hp2012 - hp1990 * (cpi2012 / cpi1990) < hp2000 * (cpi2012 / cpi2000) - hp2012 := by
  norm_num [hp1990, hp2012, hp2000, cpi1990, cpi2000, cpi2012]

inductive HPYear
  | y1990
  | y2000
  | y2005
  | y2012

def hpValue : HPYear → ℝ
  | .y1990 => 9
  | .y2000 => 135
  | .y2005 => 70
  | .y2012 => 23

/-- The inference as read: in any split of HP's value into its own worth `f` times a
market-wide multiple `s`, its own worth rose in the 1990s and fell after 2000. -/
def hpValueTracksInvention : Prop :=
  ∀ f s : HPYear → ℝ, (∀ t, hpValue t = f t * s t) → f .y1990 < f .y2000 ∧ f .y2005 < f .y2000

theorem hpValueTracksInvention_refuted : ¬hpValueTracksInvention := by
  intro h
  have := (h (fun _ => 1) hpValue (fun t => by simp)).1
  norm_num at this

/-- With the market multiple held fixed (no bubble), the figures do show HP's own worth
rising and then falling. -/
def hpTracksIfNoBubble : Prop :=
  ∀ (f s : HPYear → ℝ) (c : ℝ), 0 < c → (∀ t, s t = c) → (∀ t, hpValue t = f t * s t) →
    f .y1990 < f .y2000 ∧ f .y2005 < f .y2000

theorem hpTracksIfNoBubble_holds : hpTracksIfNoBubble := by
  intro f s c hc hs hv
  have h1 := hv .y1990
  have h2 := hv .y2000
  have h3 := hv .y2005
  simp only [hs, hpValue] at h1 h2 h3
  constructor
  · by_contra hle
    have := mul_le_mul_of_nonneg_right (not_lt.mp hle) hc.le
    linarith
  · by_contra hle
    have := mul_le_mul_of_nonneg_right (not_lt.mp hle) hc.le
    linarith

/-! ## The case for secrets -/

theorem wiles_years : (1995 : ℤ) - 1637 = 358 ∧ (1995 : ℤ) - 1986 = 9 := by norm_num

/-- Fermat's conjecture as the book words it: no integers a, b, c satisfy aⁿ + bⁿ = cⁿ for
any n > 2. -/
def fermatAsWorded : Prop := ∀ (a b c : ℤ) (n : ℕ), 2 < n → a ^ n + b ^ n ≠ c ^ n

theorem fermatAsWorded_false : ¬fermatAsWorded :=
  fun h => h 0 1 1 3 (by norm_num) (by norm_num)

/-- The usual statement: positive integers. -/
def fermatPositive : Prop :=
  ∀ (a b c n : ℕ), 2 < n → 0 < a → 0 < b → 0 < c → a ^ n + b ^ n ≠ c ^ n

theorem fermatPositive_iff : fermatPositive ↔ FermatLastTheorem := by
  constructor
  · intro h n hn a b c ha hb hc
    exact h a b c n hn (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hc)
  · intro h a b c n hn ha hb hc
    exact h n hn a b c ha.ne' hb.ne' hc.ne'

/-- Whoever never starts (effort 0) never reaches a hard idea; enough effort does. -/
theorem never_start_never_find (m : ℝ) (i : Idea) (hm : 0 ≤ m) (hh : hard m i) :
    ¬reached 0 i ∧ reached i.effort i :=
  ⟨fun hr => absurd hr.2 (not_le.mpr (lt_of_le_of_lt hm hh.2)), hh.1, le_refl _⟩

/-- Usefulness is not evidence: the belief can be needed for discovery in a world with no
secrets at all. -/
theorem belief_not_evidence :
    ∃ (secretsExist found searched believed : Prop), (found → searched) ∧ (searched → believed) ∧
      (found → secretsExist) ∧ believed ∧ ¬secretsExist :=
  ⟨False, False, True, True, False.elim, fun _ => trivial, id, trivial, id⟩

/-- Belief pays when the odds are good, and need not pay otherwise. -/
theorem belief_pays_if_odds :
    (∀ p V c : ℝ, c ≤ p * V → 0 ≤ p * V - c) ∧
      ¬∀ p V c : ℝ, 0 ≤ p → 0 ≤ V → 0 ≤ c → 0 ≤ p * V - c := by
  refine ⟨fun p V c h => by linarith, fun h => ?_⟩
  have := h 0 0 1 le_rfl le_rfl zero_le_one
  norm_num at this

/-- As read: if some great company once overlooked has since been found (`F`, inside the set
`S` of possible great companies), some great company remains to be started. -/
def simplicityArgument : Prop := ∀ (S F : Set ℕ), F ⊆ S → F.Nonempty → (S \ F).Nonempty

theorem simplicityArgument_refuted : ¬simplicityArgument := by
  intro h
  obtain ⟨x, hxS, hxF⟩ := h {0} {0} subset_rfl (Set.singleton_nonempty 0)
  exact hxF hxS

/-- With the missing premise that the stock of possible great companies is unbounded. -/
def simplicityIfStockUnbounded : Prop := ∀ (S F : Set ℕ), S.Infinite → F.Finite → (S \ F).Infinite

theorem simplicityIfStockUnbounded_holds : simplicityIfStockUnbounded :=
  fun _ _ hS hF => hS.sdiff hF

/-! ## How to find secrets -/

inductive Subject
  | physicalWorld
  | people
  | mathematics
  deriving DecidableEq

/-- The secrets the chapter itself names, with what each is about. -/
def chapterSecrets : List (String × Subject) :=
  [("the relation between a triangle's sides", .mathematics),
   ("Fermat's Last Theorem", .mathematics),
   ("spare rooms and spare cars", .people),
   ("competition and capitalism are opposites", .people),
   ("what people should eat", .physicalWorld)]

/-- As defined: every secret is about the physical world or about people. -/
def twoKindsCover : Prop := ∀ x ∈ chapterSecrets, x.2 = .physicalWorld ∨ x.2 = .people

theorem twoKindsCover_refuted : ¬twoKindsCover := by
  intro h
  have := h ("Fermat's Last Theorem", .mathematics) (by simp [chapterSecrets])
  simp at this

/-- Widened: "natural" means "not about people". -/
def twoKindsWidened : Prop := ∀ x ∈ chapterSecrets, x.2 ≠ .people ∨ x.2 = .people

theorem twoKindsWidened_holds : twoKindsWidened := fun x _ => (eq_or_ne x.2 .people).symm

/-- The physics PhD's inference: whoever knows the natural secrets knows all secrets. -/
def fundamentalKnowsAll : Prop :=
  ∀ (S : Type) (natural known : S → Prop), (∀ s, natural s → known s) → ∀ s, known s

theorem fundamentalKnowsAll_fails : ¬fundamentalKnowsAll := by
  intro h
  exact Bool.false_ne_true (h Bool (· = true) (· = true) (fun _ hs => hs) false)

inductive Route
  | empirical
  | askWhatIsTaboo

theorem two_routes :
    ∃ (subject : Subject) (reaches : Route → Prop),
      subject = .people ∧ reaches .empirical ∧ reaches .askWhatIsTaboo :=
  ⟨.people, fun _ => True, rfl, trivial, trivial⟩

/-- With `k` other equally able searchers, your chance of being first is `1 / (k + 1)`. -/
theorem fewer_searchers_better (j k : ℕ) (h : j < k) : (1 : ℝ) / (k + 1) < 1 / (j + 1) := by
  have : (j : ℝ) < k := by exact_mod_cast h
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

structure StudyField where
  matters : Bool
  standardized : Bool

def physics : StudyField := ⟨true, true⟩
def astrology : StudyField := ⟨false, false⟩
def nutrition : StudyField := ⟨true, false⟩

/-- Where to look: a field that matters and has not been standardized. -/
def promising (f : StudyField) : Prop := f.matters = true ∧ f.standardized = false

theorem fields_matrix : promising nutrition ∧ ¬promising physics ∧ ¬promising astrology := by
  simp [promising, nutrition, physics, astrology]

/-! ## What to do with secrets -/

theorem golden_mean {P : Type} (need : Set P) (h1 : need.Nonempty) (h2 : need ≠ Set.univ) :
    ∅ ⊂ need ∧ need ⊂ Set.univ :=
  ⟨Set.empty_ssubset.mpr h1, Set.ssubset_univ_iff.mpr h2⟩

/-- Telling and believing differ: `heard` is the share who have been told, and only those
told can believe. -/
theorem told_yet_secret :
    ∃ (i : Idea) (heard : ℝ), i.believers ≤ heard ∧ heard = 1 ∧ secret (1 / 10) i :=
  ⟨⟨True, True, True, 5, 0⟩, 1, show (0 : ℝ) ≤ 1 by norm_num, rfl,
    ⟨trivial, trivial, trivial, by norm_num⟩⟩

/-! ## Consistency -/

theorem ch08_consistent :
    ∃ (abolition : Practice) (pyth wiles : Idea) (price value bel : Unit → ℝ) (need : Set Bool),
      democraticPersistence {abolition} ∧ abolition.unjust ∧ abolition.persists ∧
      arbitraged (1 / 10) price value bel ∧ bubble price value () ∧
      secret (1 / 10) wiles ∧ hard 1 wiles ∧ convention (1 / 10) pyth ∧ easy 1 pyth ∧
      need.Nonempty ∧ need ≠ Set.univ := by
  refine ⟨⟨True, True, 1 / 5⟩, ⟨True, True, True, 0, 1⟩, ⟨True, True, True, 10, 0⟩,
    fun _ => 2, fun _ => 1, fun _ => 0, {true}, ?_, trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_,
    Set.singleton_nonempty _, ?_⟩
  · intro p hp _ _
    rw [Set.mem_singleton_iff] at hp
    subst hp
    norm_num
  · intro _ _
    norm_num
  · show (1 : ℝ) < 2
    norm_num
  · exact ⟨trivial, trivial, trivial, by norm_num⟩
  · exact ⟨trivial, by norm_num⟩
  · show (1 / 10 : ℝ) ≤ 1
    norm_num
  · exact ⟨trivial, by norm_num⟩
  · intro h
    have : false ∈ ({true} : Set Bool) := by
      rw [h]
      exact Set.mem_univ _
    simp at this

/-! ## The ledger -/

open ZeroToLean in
def ledger : List Claim := [
  -- Opening
  { id := "ch08.secret-defined", chapter := .ch 8, section_ := "Secrets",
    text := "A secret is an important truth that few people agree with: unknown, hard to reach but reachable. Every correct answer to the contrarian question is one.",
    kind := .definition,
    reading := "A secret: an idea that holds, matters, can be reached by some finite effort, and is believed by less than a share `few` of people. We check the definition is satisfiable.",
    prop := ∃ i : Idea, secret (1 / 10) i,
    verdict := .witnessed secret_exists },
  { id := "ch08.convention-no-edge", chapter := .ch 8, section_ := "Secrets",
    text := "A conventional truth, such as school geometry, can be important, but knowing it gives no edge; it is not a secret.",
    kind := .argument,
    reading := "Recorded as an assumption. Under this file's definitions it holds by definition: an edge from a truth needs fewer than the share `few` to believe it, and a convention is believed by at least that share (theorem convention_no_edge).",
    prop := True, verdict := .premise },
  { id := "ch08.secret-to-convention", chapter := .ch 8, section_ := "Secrets",
    text := "Every famous idea was once unknown; the relation between a triangle's sides was a secret for millennia and is now taught to grade schoolers.",
    kind := .empirical,
    reading := "Secret and convention are states of an idea at a time. One truth at two dates: hard and believed by none, then easy and believed by all. The history itself is not checked.",
    prop := secret (1 / 10) (pythagoras 0) ∧ hard 1 (pythagoras 0) ∧
      convention (1 / 10) (pythagoras 1) ∧ easy 1 (pythagoras 1),
    verdict := .witnessed pythagoras_secret_then_convention,
    note := "Consistent. Outside the book: historians credit Babylonian scribes with the relation before Pythagoras; that fits the book's idea that a secret can be held by a few." },
  { id := "ch08.contrarian-needs-secrets", chapter := .ch 8, section_ := "Secrets",
    text := "If everything conventional is already right and everything has been done, the contrarian question has no good answers; contrarian thinking needs secrets.",
    kind := .argument,
    reading := "Recorded as an assumption. Under this file's definitions it holds by definition: a good answer to the contrarian question is an important, reachable truth believed by fewer than `few`, which is a secret, so a world with no secrets has none (theorem contrarian_needs_secrets).",
    prop := True, verdict := .premise },
  { id := "ch08.mysteries", chapter := .ch 8, section_ := "Secrets",
    text := "Some things we don't understand may be impossible to figure out: mysteries, not secrets. Difficult things can be achieved; impossible ones cannot.",
    kind := .definition,
    reading := "A mystery: no finite effort reaches it. Reached with budget b: doable and needing at most b.",
    prop := ∀ (m : ℝ) (i : Idea), (hard m i → ∃ b, reached b i) ∧ (impossible i → ∀ b, ¬reached b i),
    verdict := .proved hard_vs_impossible },
  { id := "ch08.string-theory-undecided", chapter := .ch 8, section_ := "Secrets",
    text := "Is string theory merely difficult, or an impossible mystery? The difference matters.",
    kind := .argument,
    reading := "We ask whether failed effort can settle which it is. For any amount of effort E spent without success, we look for a hard idea and an impossible one with the same record.",
    prop := ∀ m E : ℝ, ∃ i j : Idea, hard m i ∧ impossible j ∧ ¬reached E i ∧ ¬reached E j,
    verdict := .proved failure_cannot_tell,
    note := "The difference matters but no record of failure reveals it. This backs the chapter's later point that 358 years of failure on Fermat did not show the task was impossible." },
  { id := "ch08.valuable-company-is-secret", chapter := .ch 8, section_ := "Secrets",
    text := "Every correct answer to 'what valuable company is nobody building?' is necessarily a secret: important and unknown.",
    kind := .argument,
    reading := "A correct answer: a valuable, doable company nobody is building. 'Necessarily a secret' read as: the opportunity is known to fewer than `few` people.",
    prop := everyCorrectAnswerIsSecret,
    verdict := .repaired everyCorrectAnswerIsSecretIfKnownGetsBuilt everyCorrectAnswer_refuted
      everyCorrectAnswer_repaired,
    flaw := some .nonSequitur, minor := true,
    note := "'Nobody is building it' gives 'few know it' only if widely known, doable, valuable companies get built. That premise is mild and fits the book's view that known opportunities are competed away, so this is an unstated assumption more than a gap." },
  { id := "ch08.many-secrets-many-companies", chapter := .ch 8, section_ := "Secrets",
    text := "If there are many secrets left, there are probably many world-changing companies yet to start.",
    kind := .argument,
    reading := "If each secret leads to a company with chance p ≥ 0, the expected number of companies p·n does not fall as the number of secrets n grows.",
    prop := ∀ p : ℝ, 0 ≤ p → Monotone (fun n : ℕ => p * n),
    verdict := .proved more_secrets_more_companies },
  { id := "ch08.unknown-means-hard", chapter := .ch 8, section_ := "Secrets",
    text := "Ideas come in three kinds: conventions are easy, secrets are hard but doable, mysteries are impossible. What is unknown but doable is hard.",
    kind := .framework,
    reading := "Belief share and effort are separate features. The book's mapping read as: with the threshold m for 'minimal effort' fixed (1 unit here, as elsewhere in this file), every secret (doable, important, believed by few) needs more than m. The counter-model, a secret that takes no more than m, works for any fixed m (theorem unknownMeansHard_refuted).",
    prop := unknownMeansHard 1,
    verdict := .repaired unknownMeansHardIfEasyIsKnown (unknownMeansHard_refuted 1) unknownMeansHard_repaired,
    flaw := some .falseDilemma,
    note := "The three names cover only three of four cells: an idea can be easy to reach yet believed by few. The mapping holds only if every easy truth is already widely believed. The chapter's own Airbnb and Facebook cases, 'elementary in retrospect', sit in the missing cell unless 'hard' means 'hard to notice' rather than 'hard to do'." },
  -- Why aren't people looking for secrets?
  { id := "ch08.most-act-no-secrets", chapter := .ch 8, section_ := "Why Aren't People Looking for Secrets?",
    text := "Most people act as if there were no secrets left to find.",
    kind := .empirical, reading := "A claim about behaviour; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch08.kaczynski-bio", chapter := .ch 8, section_ := "Why Aren't People Looking for Secrets?",
    text := "Kaczynski entered Harvard at 16, earned a math PhD, taught at Berkeley and ran a 17-year bombing campaign; his 35,000-word manifesto, published at the FBI's request, led his brother to turn him in.",
    kind := .empirical, reading := "Historical facts; recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch08.kaczynski-happiness", chapter := .ch 8, section_ := "Why Aren't People Looking for Secrets?",
    text := "Kaczynski: to be happy, a person needs goals that take effort and must attain some of them.",
    kind := .definition,
    reading := "Happy: some pursued goal is doable, needs more than minimal effort m from this person, and is attained. We check the condition is satisfiable.",
    prop := ∃ (goals : Set Goal) (attained : Goal → Prop), kHappy 1 goals attained,
    verdict := .witnessed kHappy_satisfiable },
  { id := "ch08.trichotomy", chapter := .ch 8, section_ := "Why Aren't People Looking for Secrets?",
    text := "Goals split into three groups: met with minimal effort, met with serious effort, never met however hard one tries; the easy, the hard and the impossible.",
    kind := .framework,
    reading := "Easy: doable with effort at most m. Hard: doable with effort above m. Impossible: not doable.",
    prop := ∀ (m : ℝ) (i : Idea), (easy m i ∨ hard m i ∨ impossible i) ∧ ¬(easy m i ∧ hard m i) ∧
      ¬(easy m i ∧ impossible i) ∧ ¬(hard m i ∧ impossible i),
    verdict := .proved effortTrichotomy,
    note := "A partition: every goal is in exactly one group." },
  { id := "ch08.kaczynski-argument", chapter := .ch 8, section_ := "Why Aren't People Looking for Secrets?",
    text := "Kaczynski argued that modern people are depressed because the world's hard problems are solved; what is left is easy or impossible. The book calls the manifesto eerily cogent.",
    kind := .argument,
    reading := "Kaczynski's view as the book reports it, recorded as an assumption; the book rejects it rather than arguing for it. For the record, his step (every goal is solved by someone or undoable, so no goal needs serious effort from me) does not follow (theorem kaczynskiStep_refuted) unless 'solved by someone' implies 'easy for me' (theorem kaczynskiStep_repaired).",
    prop := True, verdict := .premise,
    note := "Kaczynski's view, reported and rejected. The step equivocates on 'hard' (unsolved by anyone versus needing my effort), but that is Kaczynski's flaw, not the author's." },
  { id := "ch08.hipsters", chapter := .ch 8, section_ := "Why Aren't People Looking for Secrets?",
    text := "Kaczynski's loss of faith in the technological frontier is all around us; hipster nostalgia for an optimistic past is a sign of it.",
    kind := .empirical, reading := "Cultural observation; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch08.fundamentalism", chapter := .ch 8, section_ := "Why Aren't People Looking for Secrets?",
    text := "Fundamentalists allow no middle ground: easy truths children recite, and mysteries beyond question; the zone of hard truths is heresy.",
    kind := .framework,
    reading := "A worldview W is fundamentalist when no idea in it is hard. Read as a definition of fundamentalism, not a survey of fundamentalists.",
    prop := ∀ (m : ℝ) (W : Set Idea), fundamentalist m W ↔ ∀ i ∈ W, easy m i ∨ impossible i,
    verdict := .proved fundamentalist_iff,
    note := "With the trichotomy, 'no hard zone' and 'everything is easy or a mystery' are the same claim, so the description is coherent." },
  { id := "ch08.fundamentalist-examples", chapter := .ch 8, section_ := "Why Aren't People Looking for Secrets?",
    text := "Religious fundamentalism, environmentalism ('Mother Nature knows best') and free-market faith ('the market knows more than you') share this two-tier logic.",
    kind := .empirical, reading := "Characterizations of three outlooks; recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch08.map-and-frontier", chapter := .ch 8, section_ := "Why Aren't People Looking for Secrets?",
    text := "There are no blank spaces left on the map; yet one last earthly frontier remains in the ocean depths.",
    kind := .argument,
    reading := "Read 'the map' as the map of the land surface. The two statements look contradictory if 'no blank spaces' means 'nothing on earth unexplored'.",
    prop := ∃ (onMap explored : Bool → Prop), (∀ p, onMap p → explored p) ∧ ∃ p, ¬onMap p ∧ ¬explored p,
    verdict := .witnessed map_and_frontier,
    note := "A fair reading reconciles them: everything on the map is explored and the ocean frontier is off it." },
  { id := "ch08.four-trends", chapter := .ch 8, section_ := "Why Aren't People Looking for Secrets?",
    text := "Four social trends have rooted out belief in secrets: incrementalism, risk aversion, complacency and flatness.",
    kind := .framework,
    reading := "A causal claim about four distinct trends, recorded as an assumption. The text gives no reason the list is complete; geography is named separately as a natural cause.",
    prop := True, verdict := .premise },
  { id := "ch08.incrementalism", chapter := .ch 8, section_ := "Why Aren't People Looking for Secrets?",
    text := "School teaches small steps: learning what is not on the test earns no credit, while doing exactly what is asked a bit better than peers earns an A.",
    kind := .argument,
    reading := "The grade depends only on the tested score; learning off the test costs c > 0. Then extra learning lowers the student's net payoff.",
    prop := ∀ (grade : ℝ → ℝ → ℝ), (∀ s a b, grade s a = grade s b) →
      ∀ s extra c : ℝ, 0 < c → grade s extra - c < grade s 0,
    verdict := .proved off_test_learning_unrewarded },
  { id := "ch08.academics", chapter := .ch 8, section_ := "Why Aren't People Looking for Secrets?",
    text := "The same incentive runs up the tenure track, so academics chase many trivial publications instead of new frontiers.",
    kind := .empirical, reading := "A claim about academic incentives; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch08.risk-aversion", chapter := .ch 8, section_ := "Why Aren't People Looking for Secrets?",
    text := "A secret by definition has not been vetted by the mainstream, so if your goal is never to make a mistake you should not look for secrets.",
    kind := .argument,
    reading := "Acting on convention errs with chance q ≥ 0; acting on an unvetted idea adds a chance r > 0. Searching then raises the chance of error and makes it positive.",
    prop := ∀ q r : ℝ, 0 ≤ q → 0 < r → q < q + r ∧ 0 < q + r,
    verdict := .proved fun q r hq hr => ⟨by linarith, by linarith⟩,
    note := "Valid as a comparison. Under the chapter's own view that conventions can be wrong (bubbles, slavery), q > 0 too, so the goal of never erring cannot be met either way." },
  { id := "ch08.lonely-and-wrong", chapter := .ch 8, section_ := "Why Aren't People Looking for Secrets?",
    text := "Being lonely but right is hard; being lonely and wrong can be unbearable.",
    kind := .empirical, reading := "A psychological claim; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch08.complacency", chapter := .ch 8, section_ := "Why Aren't People Looking for Secrets?",
    text := "Elites have the most freedom to explore but believe in secrets least: why search when you can collect rents on what has already been done?",
    kind := .argument,
    reading := "Search pays p·V − c (chance of success times value, minus cost); rents pay R; one searches only if search beats rents. The paradox of elites with the most ability: someone who would not search at ability p and rents R still does not search with more ability p′ if the rents rise by at least the extra expected gain (p′ − p)·V.",
    prop := ∀ p p' V c R R' : ℝ, ¬searches p V c R → (p' - p) * V ≤ R' - R → ¬searches p' V c R',
    verdict := .proved rents_deter_the_able },
  { id := "ch08.set-for-life", chapter := .ch 8, section_ := "Why Aren't People Looking for Secrets?",
    text := "Elite schools tell new students they are set for life, which is probably true only if you don't believe it.",
    kind := .argument,
    reading := "'True only if you don't believe it': for each student, being set implies not believing it. A model shows this is satisfiable, with some students set and some believing.",
    prop := ∃ (believes isSet : Bool → Prop), (∀ s, isSet s → ¬believes s) ∧ (∃ s, isSet s) ∧
      ∃ s, believes s,
    verdict := .witnessed set_for_life,
    note := "Self-referential but consistent: every student who accepts the dean's message is wrong about it, and some who reject it are right." },
  { id := "ch08.flatness", chapter := .ch 8, section_ := "Why Aren't People Looking for Secrets?",
    text := "In a 'flat' world people ask: if something new could be found, wouldn't someone smarter in the global talent pool have found it already? This doubt stops them looking.",
    kind := .argument,
    reading := "The doubt as an inference: if some able person exists, the secret has been found; found means some able person looked. The book treats the doubt as mistaken.",
    prop := ¬flatnessInference ∧
      ∀ (Person : Type) (able looked : Person → Prop) (found : Prop),
        (found ↔ ∃ p, able p ∧ looked p) → (∀ p, ¬looked p) → ¬found,
    verdict := .proved ⟨flatness_invalid, flatness_self_fulfilling⟩,
    note := "The book is right that the doubt is invalid: ability is not search. Worse for the doubt, if every able person accepts it, nobody looks and nothing is found." },
  { id := "ch08.no-cults", chapter := .ch 8, section_ := "Why Aren't People Looking for Secrets?",
    text := "Today you can't start a cult; forty years ago people were more open to hidden knowledge. Fewer crazy cults is a gain, bought with our sense of wonder.",
    kind := .empirical, reading := "Social history and a value judgement; recorded as assumptions.",
    prop := True, verdict := .premise },
  -- The world according to convention
  { id := "ch08.no-secrets-all-solved", chapter := .ch 8, section_ := "The World According to Convention",
    text := "If you don't believe in secrets, you must believe we have already solved all great questions.",
    kind := .argument,
    reading := "Recorded as an assumption. 'Great questions' read as the answerable ones: important truths some effort can reach, and 'solved' as widely believed. Under this file's definition of a secret the claim then holds by definition. Read literally, mysteries would be a counterexample, but the chapter's own fundamentalism passage shows a no-secrets view leaves them as mysteries, not as solved.",
    prop := True, verdict := .premise },
  { id := "ch08.hidden-injustice", chapter := .ch 8, section_ := "The World According to Convention",
    text := "A world without secrets would understand justice perfectly: saying no secrets are left means our society has no hidden injustices.",
    kind := .argument,
    reading := "Read with premise D from the same paragraph (see ch08.democratic-persistence: an unjust practice that persists is seen as unjust by fewer than half). Then a world with no secrets keeps no unjust practice at all. The step from 'no secrets' to 'no hidden injustice' alone holds by definition here (theorem no_secrets_no_hidden_injustice).",
    prop := ∀ P : Set Practice, democraticPersistence P → noSecrets (1 / 2) (injusticeIdea '' P) →
      ∀ p ∈ P, p.unjust → ¬p.persists,
    verdict := .proved no_secrets_no_persisting_injustice,
    note := "The conclusion is strong: with D, denying that secrets exist commits one to saying no injustice persists today, which is the book's reductio." },
  { id := "ch08.democratic-persistence", chapter := .ch 8, section_ := "The World According to Convention",
    text := "In a democracy a wrongful practice persists only while most people don't see it as unjust, so every persisting injustice involves a moral truth few recognize.",
    kind := .argument,
    reading := "Premise D: an unjust practice that persists is seen as unjust by less than half. Conclusion: 'it is unjust' is then a secret with threshold 1/2. 'Very few' in the text is weakened to 'a minority'; D only gives the latter.",
    prop := ∀ P : Set Practice, democraticPersistence P →
      ∀ p ∈ P, p.unjust → p.persists → secret (1 / 2) (injusticeIdea p),
    verdict := .proved persisting_injustice_is_secret,
    note := "Valid given D. D itself is a strong empirical premise: a majority can see a practice as unjust and keep it because it benefits them." },
  { id := "ch08.abolition", chapter := .ch 8, section_ := "The World According to Convention",
    text := "At first only a small minority of abolitionists knew slavery was evil; that view is now conventional but was a secret in the early 19th century.",
    kind := .empirical, reading := "Historical claim; recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "Enslaved people surely knew it too; since they were also a minority, the 'secret' label still fits the book's definition." },
  { id := "ch08.efficient-markets", chapter := .ch 8, section_ := "The World According to Convention",
    text := "Disbelief in secrets leads to faith in efficient markets, but financial bubbles show markets can be badly inefficient.",
    kind := .argument,
    reading := "Efficient: every price equals value. A mispricing lasts only while few see it (traders remove it otherwise), like premise D for injustice. A bubble: price above value.",
    prop := (∀ (A : Type) (few : ℝ) (price value bel : A → ℝ), arbitraged few price value bel →
        (∀ a, ¬secret few (mispricing price value bel a)) → efficient price value) ∧
      ∀ (A : Type) (price value : A → ℝ) (a : A), bubble price value a → ¬efficient price value,
    verdict := .proved markets_and_secrets,
    note := "Both halves are valid. Together they say a bubble is a secret: a mispricing few believe in." },
  { id := "ch08.belief-feeds-bubbles", chapter := .ch 8, section_ := "The World According to Convention",
    text := "The more people believe in efficiency, the bigger the bubbles get.",
    kind := .empirical, reading := "A causal claim given without data; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch08.bubbles-1999-2005", chapter := .ch 8, section_ := "The World According to Convention",
    text := "In 1999 nobody wanted to believe the internet was overvalued; in 2005 Greenspan saw only local 'froth' in housing; then prices fell nationwide and the 2008 crisis wiped out trillions.",
    kind := .empirical, reading := "Historical claims; recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch08.hp-figures", chapter := .ch 8, section_ := "The World According to Convention",
    text := "HP was worth $135 billion in mid-2000 and $70 billion by 2005, roughly half of its value five years earlier.",
    kind := .numeric,
    reading := "'Roughly half' read as between 45% and 55%.",
    prop := (45 / 100 : ℝ) ≤ hp2005 / hp2000 ∧ hp2005 / hp2000 ≤ 55 / 100 ∧ (2005 : ℤ) - 2000 = 5,
    verdict := .computed hp_half,
    note := "70/135 ≈ 0.52." },
  { id := "ch08.hp-inflation", chapter := .ch 8, section_ := "The World According to Convention",
    text := "By late 2012 HP was worth $23 billion, not much more than its $9 billion of 1990 after adjusting for inflation.",
    kind := .numeric,
    reading := "Inflation from US CPI-U annual averages (BLS, outside the book): 1990 = 130.7, 2000 = 172.2, 2012 = 229.594. Recomputed: $9 billion in 1990 is about $15.8 billion in 2012 dollars, so the printed $23 billion is 45% to 46% more; in real terms it is much closer to the 1990 value than to the 2000 peak (about $180 billion).",
    prop := 145 / 100 * (hp1990 * (cpi2012 / cpi1990)) < hp2012 ∧
      hp2012 < 146 / 100 * (hp1990 * (cpi2012 / cpi1990)) ∧
      hp2012 - hp1990 * (cpi2012 / cpi1990) < hp2000 * (cpi2012 / cpi2000) - hp2012,
    verdict := .computed hp_inflation,
    note := "'Not much more' is generous for 46% more, though fair next to the real peak." },
  { id := "ch08.hp-products", chapter := .ch 8, section_ := "The World According to Convention",
    text := "HP invented through the 1990s (DeskJet 500C 1991, OmniBook 1993, OfficeJet 1994), then from late 1999 stopped: HP Services in 2001, the Compaq merger in 2002.",
    kind := .empirical, reading := "Company history; recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch08.hp-invention-caused", chapter := .ch 8, section_ := "The World According to Convention",
    text := "HP's product expansion paid off with a $135 billion value by mid-2000; after it stopped inventing, and as a result of that, its value fell to $70 billion and then $23 billion.",
    kind := .argument,
    reading := "Split HP's value into its own worth f (from invention) times a market-wide multiple s. The causal claim read as: the printed values force f to rise in the 1990s and fall after 2000.",
    prop := hpValueTracksInvention,
    verdict := .repaired hpTracksIfNoBubble hpValueTracksInvention_refuted hpTracksIfNoBubble_holds,
    flaw := some .nonSequitur,
    note := "The figures fit a constant f with a moving market multiple. Mid-2000 was the top of the tech bubble the same chapter says the market refused to see, so the rise and fall need not reflect invention. The inference works only if the market multiple is held fixed, for example by comparing HP with its sector." },
  { id := "ch08.hp-board", chapter := .ch 8, section_ := "The World According to Convention",
    text := "HP's board split into a technology faction led by Tom Perkins and a governance faction led by Patricia Dunn; Dunn's effort to find a press leaker disgraced the board.",
    kind := .empirical, reading := "Company history; recorded as assumptions.",
    prop := True, verdict := .premise,
    note := "Public accounts of the 2006 affair describe pretexting to get phone records; the book's 'wiretaps' is loose. Not checked by Lean." },
  -- The case for secrets
  { id := "ch08.wiles-years", chapter := .ch 8, section_ := "The Case for Secrets",
    text := "Fermat posed the conjecture in 1637; Wiles started in 1986 and proved it in 1995, after 358 years of failure by others and nine years of his own work.",
    kind := .numeric,
    reading := "Year differences.",
    prop := (1995 : ℤ) - 1637 = 358 ∧ (1995 : ℤ) - 1986 = 9,
    verdict := .computed wiles_years },
  { id := "ch08.fermat-statement", chapter := .ch 8, section_ := "The Case for Secrets",
    text := "Fermat conjectured that no integers a, b and c satisfy aⁿ + bⁿ = cⁿ for any integer n greater than 2.",
    kind := .numeric,
    reading := "Literal: a, b, c range over all integers. Charitable: positive integers, the usual statement, which is exactly Mathlib's FermatLastTheorem. Mathlib proves the cases n = 3 and n = 4; Wiles's full proof is not yet formalized.",
    prop := fermatAsWorded,
    verdict := .repaired ((fermatPositive ↔ FermatLastTheorem) ∧ FermatLastTheoremFor 3 ∧ FermatLastTheoremFor 4)
      fermatAsWorded_false ⟨fermatPositive_iff, fermatLastTheoremThree, fermatLastTheoremFour⟩,
    flaw := some .numericError, minor := true,
    note := "As worded, trivial solutions such as 0³ + 1³ = 1³ make it false. With 'positive integers', the standard statement, it is Mathlib's FermatLastTheorem." },
  { id := "ch08.search-needs-belief", chapter := .ch 8, section_ := "The Case for Secrets",
    text := "You can't find secrets without looking; if you think something hard is impossible, you'll never start. Wiles needed faith in secrets.",
    kind := .argument,
    reading := "In the effort model: whoever thinks a hard idea impossible never starts, so spends effort 0 (taken as given). A hard idea needs more than the minimal effort m ≥ 0, so a budget of 0 never reaches it, while a budget equal to the idea's own effort does.",
    prop := ∀ (m : ℝ) (i : Idea), 0 ≤ m → hard m i → ¬reached 0 i ∧ reached i.effort i,
    verdict := .proved never_start_never_find },
  { id := "ch08.effective-not-actual", chapter := .ch 8, section_ := "The Case for Secrets",
    text := "Belief in secrets is an effective truth; the actual truth is that many more secrets are left.",
    kind := .argument,
    reading := "Is the case about usefulness or truth? We check that 'belief is needed for discovery' is compatible with a world that has no secrets at all.",
    prop := ∃ (secretsExist found searched believed : Prop), (found → searched) ∧ (searched → believed) ∧
      (found → secretsExist) ∧ believed ∧ ¬secretsExist,
    verdict := .witnessed belief_not_evidence,
    note := "Usefulness of the belief is no evidence that secrets exist. The book keeps the two apart, calling one 'effective' and asserting the other separately as 'the actual truth', so there is no wishful-thinking fallacy." },
  { id := "ch08.effective-truth-pays", chapter := .ch 8, section_ := "The Case for Secrets",
    text := "Belief in secrets is an effective truth: it works.",
    kind := .argument,
    reading := "A claim about usefulness, recorded as an assumption. In a simple model (a search succeeds with chance p, is worth V, costs c) belief pays when p·V ≥ c and need not pay otherwise (theorem belief_pays_if_odds); which case holds is the empirical question.",
    prop := True, verdict := .premise,
    note := "The 'never start' argument counts only the cost of thinking a hard thing impossible. The opposite error, treating a mystery as a secret (the string-theory worry), also costs. The book's next claim, that secrets are plentiful, supplies the good odds that make the belief pay." },
  { id := "ch08.many-secrets-left", chapter := .ch 8, section_ := "The Case for Secrets",
    text := "Many more secrets are left to find in science, medicine and engineering, but they yield only to relentless searchers.",
    kind := .empirical, reading := "A claim about the world; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch08.grand-ambitions", chapter := .ch 8, section_ := "The Case for Secrets",
    text := "We could cure cancer and the diseases of aging, find new energy, travel faster and settle new frontiers, but only if we demand to know these secrets.",
    kind := .normative, reading := "Aspirations; recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch08.spare-capacity", chapter := .ch 8, section_ := "The Case for Secrets",
    text := "Airbnb, Lyft and Uber were built on open but unsuspected secrets: spare rooms and spare cars that others ignored.",
    kind := .empirical, reading := "Company histories; recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch08.simplicity-argument", chapter := .ch 8, section_ := "The Case for Secrets",
    text := "Insights that look elementary in retrospect have supported valuable businesses, so many great companies must remain to be started.",
    kind := .argument,
    reading := "S: the possible great companies; F: those already found, including the simple ones. 'Must remain' read as following with certainty, though only that at least one is left. It does not: the stock could be used up. It does follow if the stock is unbounded, which the chapter asserts separately.",
    prop := simplicityArgument,
    verdict := .repaired simplicityIfStockUnbounded simplicityArgument_refuted simplicityIfStockUnbounded_holds,
    flaw := some .hastyGeneralization, minor := true,
    note := "Valuable ideas that stayed overlooked despite being simple make it likely that more remain, not certain. 'Must remain' overstates an inductive inference, and the chapter asserts the large stock separately." },
  -- How to find secrets
  { id := "ch08.two-kinds", chapter := .ch 8, section_ := "How to Find Secrets",
    text := "There are two kinds of secrets: secrets of nature, found by studying the physical world, and secrets about people.",
    kind := .framework,
    reading := "Natural secrets as defined: about the physical world. Tested against the secrets the chapter itself names, two of which (Pythagoras, Fermat) are mathematics.",
    prop := twoKindsCover,
    verdict := .repaired twoKindsWidened twoKindsCover_refuted twoKindsWidened_holds,
    flaw := some .falseDilemma, minor := true,
    note := "The chapter's opening secrets (Pythagoras, Fermat) are mathematics, which fits 'the physical world' only loosely. Read 'nature' as 'not about people' and the split covers them as a rough guide to where to look." },
  { id := "ch08.two-questions", chapter := .ch 8, section_ := "How to Find Secrets",
    text := "When choosing a company to build, ask: what secrets is nature not telling you, and what secrets are people not telling you?",
    kind := .normative, reading := "Advice; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch08.fundamental-not-all", chapter := .ch 8, section_ := "How to Find Secrets",
    text := "Physics PhDs think that because they know the most fundamental truths they know all truths; electromagnetism does not make you a marriage counselor.",
    kind := .argument,
    reading := "The PhD's inference: knowing every natural secret implies knowing every secret. The book says it fails.",
    prop := ¬fundamentalKnowsAll,
    verdict := .proved fundamentalKnowsAll_fails,
    note := "The book is right: a counter-model has a secret that is not natural and not known." },
  { id := "ch08.physics-phd", chapter := .ch 8, section_ := "How to Find Secrets",
    text := "At PayPal a physics PhD interrupted the first question to say he already knew it; he was wrong and was not hired.",
    kind := .empirical, reading := "Anecdote; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch08.people-secrets-underrated", chapter := .ch 8, section_ := "How to Find Secrets",
    text := "Secrets about people are underappreciated, perhaps because finding them needs no long schooling: ask what people may not talk about, what is taboo.",
    kind := .empirical, reading := "Claim and advice; recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch08.two-routes", chapter := .ch 8, section_ := "How to Find Secrets",
    text := "The natural route (a study of profits) and the human route (what managers may not say) lead to the same monopoly secret.",
    kind := .argument,
    reading := "Here 'natural' names a method (empirical study), while the definition above used it for a subject (the physical world). Read as a method, one secret about people can be reached by both routes. Only consistency is checked: nothing in the model stops it.",
    prop := ∃ (subject : Subject) (reaches : Route → Prop),
      subject = .people ∧ reaches .empirical ∧ reaches .askWhatIsTaboo,
    verdict := .witnessed two_routes,
    note := "Consistent once 'natural' is read as a method here; the word changes sense between the two paragraphs." },
  { id := "ch08.where-no-one-looks", chapter := .ch 8, section_ := "How to Find Secrets",
    text := "The best place to look for secrets is where no one else is looking.",
    kind := .argument,
    reading := "With k other equally able searchers, your chance of finding a given secret first is 1/(k+1). Fewer searchers means a better chance.",
    prop := ∀ j k : ℕ, j < k → (1 : ℝ) / (k + 1) < 1 / (j + 1),
    verdict := .proved fewer_searchers_better },
  { id := "ch08.fields-matrix", chapter := .ch 8, section_ := "How to Find Secrets",
    text := "Look for fields that matter but are not standardized: physics matters and is set in its ways, astrology doesn't matter, nutrition matters and is not a Harvard major.",
    kind := .framework,
    reading := "Two yes/no features: matters, standardized. Promising: matters and not standardized. The feature values are the book's; the check shows the rule picks out nutrition and neither of the other two.",
    prop := promising nutrition ∧ ¬promising physics ∧ ¬promising astrology,
    verdict := .witnessed fields_matrix },
  { id := "ch08.nutrition", chapter := .ch 8, section_ := "How to Find Secrets",
    text := "Most big nutrition studies are 30 to 40 years old and flawed; the food pyramid owed more to lobbying than science; we know more about distant stars than human nutrition.",
    kind := .empirical, reading := "Claims about a field; recorded as assumptions.",
    prop := True, verdict := .premise },
  -- What to do with secrets
  { id := "ch08.rarely-tell-all", chapter := .ch 8, section_ := "What to Do with Secrets",
    text := "Unless your beliefs are perfectly conventional, it is rarely wise to tell everybody everything you know; some secrets are dangerous.",
    kind := .normative, reading := "Advice; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch08.need-to-know", chapter := .ch 8, section_ := "What to Do with Secrets",
    text := "Tell whoever you need to and no more; there is always a golden mean between telling nobody and telling everybody, and that is a company.",
    kind := .argument,
    reading := "Recorded as an assumption: the people you need form a set that is neither empty (it is hard to build alone) nor everyone. Given that, telling exactly them lies strictly between the two extremes, which is a restatement (theorem golden_mean).",
    prop := True, verdict := .premise,
    note := "'Always' holds whenever those two conditions do; that the mean is a company is the book's identification, not a consequence." },
  { id := "ch08.publishing-secrets", chapter := .ch 8, section_ := "What to Do with Secrets",
    text := "This book tells everyone secrets, such as that competition and capitalism are opposites, while advising founders to share secrets only with those who need them.",
    kind := .argument,
    reading := "Does publishing a secret destroy it? A secret is defined by how many believe it, not how many have heard it. A model shows an idea can be heard by everyone and still be a secret (only those told can believe it, but few do).",
    prop := ∃ (i : Idea) (heard : ℝ), i.believers ≤ heard ∧ heard = 1 ∧ secret (1 / 10) i,
    verdict := .witnessed told_yet_secret,
    note := "No self-defeat: publishing does not make a contrarian truth believed, and the advice says 'rarely', not 'never'. If the book persuades most readers, the idea becomes a convention, as Pythagoras's did." },
  { id := "ch08.open-yet-hidden", chapter := .ch 8, section_ := "What to Do with Secrets",
    text := "Every great business is built around a secret hidden from the outside; yet Airbnb and Uber were built on open but unsuspected secrets.",
    kind := .argument,
    reading := "'Hidden' read as unbelieved by outsiders; 'open' read as available to anyone. The same model as above: heard by all, believed by few.",
    prop := ∃ (i : Idea) (heard : ℝ), i.believers ≤ heard ∧ heard = 1 ∧ secret (1 / 10) i,
    verdict := .witnessed told_yet_secret,
    note := "Looks contradictory, but the belief-based definition reconciles 'open' and 'hidden'." },
  { id := "ch08.company-conspiracy", chapter := .ch 8, section_ := "What to Do with Secrets",
    text := "A great company is a conspiracy to change the world; whoever you share the secret with becomes a fellow conspirator.",
    kind := .definition, reading := "A metaphor; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch08.hidden-paths", chapter := .ch 8, section_ := "What to Do with Secrets",
    text := "Tolkien's road goes ever on, but a later verse finds a secret gate; the road need not be infinite. Take the hidden paths.",
    kind := .normative, reading := "Closing exhortation; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch08.consistent", chapter := .ch 8, section_ := "What to Do with Secrets",
    text := "The premises the chapter's arguments use can all hold together.",
    kind := .argument,
    reading := "One model: a persisting injustice under premise D; a market with a bubble that is arbitraged only by the few who see it; a hard secret (Wiles); an easy convention (Pythagoras); a need-to-know set strictly between nobody and everybody.",
    prop := ∃ (abolition : Practice) (pyth wiles : Idea) (price value bel : Unit → ℝ) (need : Set Bool),
      democraticPersistence {abolition} ∧ abolition.unjust ∧ abolition.persists ∧
      arbitraged (1 / 10) price value bel ∧ bubble price value () ∧
      secret (1 / 10) wiles ∧ hard 1 wiles ∧ convention (1 / 10) pyth ∧ easy 1 pyth ∧
      need.Nonempty ∧ need ≠ Set.univ,
    verdict := .witnessed ch08_consistent }
]

end ZeroToLean.Ch08
