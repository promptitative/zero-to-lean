import Mathlib
import ZeroToLean.Core

/-!
# Chapter 1: The Challenge of the Future

Concepts: the contrarian question and its answer schema, two senses of "the future",
horizontal (1 → n, globalization) against vertical (0 → 1, technology) progress and the
2×2 of eras, the resource argument against globalization without new technology,
zero-sum societies, and the startup as the right size of group for doing new things.
-/

namespace ZeroToLean.Ch01

/-! ## The contrarian question

"What important truth do very few people agree with you on?" A statement is a good answer
when it is true, important, and the share of people who agree with it is at most a small
bound `ε`. -/

/-- A good answer: true, important, and held by at most a share `ε` of people. -/
def goodAnswer (truth important : Prop) (agree ε : ℝ) : Prop :=
  truth ∧ important ∧ agree ≤ ε

/-- Anything held by more than `ε` of people is not a good answer, however true. -/
theorem popular_not_good (t i : Prop) (agree ε : ℝ) (h : ε < agree) :
    ¬goodAnswer t i agree ε := by
  rintro ⟨-, -, hle⟩
  linarith

/-- School knowledge is agreed on by a share `θ > ε`, so it cannot be a good answer. -/
theorem school_not_good (t i : Prop) (agree θ ε : ℝ) (hθ : ε < θ) (htaught : θ ≤ agree) :
    ¬goodAnswer t i agree ε :=
  popular_not_good t i agree ε (lt_of_lt_of_le hθ htaught)

/-- With `ε < 1/2`, a good answer is held by a minority: saying it is unpopular. -/
theorem good_is_unpopular (t i : Prop) (agree ε : ℝ) (hε : ε < 1 / 2)
    (h : goodAnswer t i agree ε) : agree < 1 / 2 := by
  obtain ⟨-, -, hle⟩ := h
  linarith

/-- Insight is rare (rate `g`), courage rarer (rate `c < g`). If a good answer needs both and
they are independent, good answers are rarer than either. -/
theorem genius_and_courage (g c : ℝ) (hc : 0 ≤ c) (hg : g ≤ 1) (hcg : c < g) :
    g * c ≤ c ∧ g * c < g := by
  have h1 : g * c ≤ c := by nlinarith [mul_nonneg hc (sub_nonneg.mpr hg)]
  exact ⟨h1, by linarith⟩

/-- Opinion on a statement `x` and its opposite. `pro`: the share who believe `x`; `con`: the
share who believe the opposite. Nobody holds both. -/
structure OpinionSplit where
  pro : ℝ
  con : ℝ
  pro_nonneg : 0 ≤ pro
  con_nonneg : 0 ≤ con
  sum_le : pro + con ≤ 1

/-- One side of a familiar debate: both sides hold at least `δ > ε`, so neither side is a good
answer. -/
theorem debate_side_not_good (t i : Prop) (s : OpinionSplit) (δ ε : ℝ) (hδ : ε < δ)
    (hpro : δ ≤ s.pro) (hcon : δ ≤ s.con) :
    ¬goodAnswer t i s.pro ε ∧ ¬goodAnswer t i s.con ε :=
  ⟨popular_not_good t i _ ε (by linarith), popular_not_good t i _ ε (by linarith)⟩

/-- The schema "most people believe x, but the truth is the opposite of x": if all but a share
`ε` believe `x`, at most `ε` believe the opposite. -/
theorem schema_gives_few (s : OpinionSplit) (ε : ℝ) (h : 1 - ε ≤ s.pro) : s.con ≤ ε := by
  have := s.sum_le
  linarith

/-- With "most" read as a bare majority, the schema gives only a minority. -/
theorem schema_weak (s : OpinionSplit) (h : 1 / 2 < s.pro) : s.con < 1 / 2 := by
  have := s.sum_le
  linarith

/-- A truth nobody has an opinion on: held by very few, with no majority on the other side. -/
def noOpinion : OpinionSplit := ⟨0, 0, le_refl 0, le_refl 0, by norm_num⟩

theorem schema_not_necessary : noOpinion.con ≤ 0 ∧ ¬(1 / 2 < noOpinion.pro) := by
  norm_num [noOpinion]

/-- Agreement changes over time. An answer stops being good once more than `ε` agree. -/
theorem spread_ends_contrarian (t i : Prop) (agree : ℕ → ℝ) (ε : ℝ) (k : ℕ)
    (h : ε < agree k) : ¬goodAnswer t i (agree k) ε :=
  popular_not_good t i _ ε h

/-- A good answer at time 0 that is no longer good at time 1, after it spread. -/
theorem good_then_not : ∃ agree : ℕ → ℝ,
    goodAnswer True True (agree 0) (1 / 10) ∧ ¬goodAnswer True True (agree 1) (1 / 10) :=
  ⟨fun k => (k : ℝ), by norm_num [goodAnswer], popular_not_good _ _ _ _ (by norm_num)⟩

/-! ## Two senses of "the future" -/

/-- Minimal sense: every moment after `now`. -/
def minimalFuture (now : ℝ) : Set ℝ := {t | now < t}

/-- Distinctive sense: the later moments at which the world looks different from today. -/
def distinctFuture {W : Type} (world : ℝ → W) (now : ℝ) : Set ℝ :=
  {t | now < t ∧ world t ≠ world now}

theorem distinct_sub_minimal {W : Type} (world : ℝ → W) (now : ℝ) :
    distinctFuture world now ⊆ minimalFuture now := fun _ h => h.1

/-- If nothing changes for 100 years, the future is more than 100 years away. -/
theorem static_century {W : Type} (world : ℝ → W) (now : ℝ)
    (h : ∀ t, now ≤ t → t ≤ now + 100 → world t = world now) :
    ∀ t ∈ distinctFuture world now, now + 100 < t := by
  intro t ht
  obtain ⟨hlt, hne⟩ := ht
  by_contra hle
  exact hne (h t hlt.le (not_lt.mp hle))

/-- If things change radically within a decade, the future is at most a decade away. -/
theorem radical_decade {W : Type} (world : ℝ → W) (now : ℝ)
    (h : ∃ t, now < t ∧ t ≤ now + 10 ∧ world t ≠ world now) :
    ∃ t ∈ distinctFuture world now, t ≤ now + 10 := by
  obtain ⟨t, h1, h2, h3⟩ := h
  exact ⟨t, ⟨h1, h3⟩, h2⟩

/-- When the future arrives: the first moment (the infimum) of the distinctive future. -/
noncomputable def futureArrives {W : Type} (world : ℝ → W) (now : ℝ) : ℝ :=
  sInf (distinctFuture world now)

/-- A radical change within a decade means the future arrives within a decade. -/
theorem future_within_decade {W : Type} (world : ℝ → W) (now : ℝ)
    (h : ∃ t, now < t ∧ t ≤ now + 10 ∧ world t ≠ world now) :
    futureArrives world now ≤ now + 10 := by
  obtain ⟨t, h1, h2, h3⟩ := h
  have hbdd : BddBelow (distinctFuture world now) := ⟨now, fun s hs => hs.1.le⟩
  have ht : t ∈ distinctFuture world now := ⟨h1, h3⟩
  exact (csInf_le hbdd ht).trans h2

/-- "The future is going to be different" holds by definition in the distinctive sense. -/
theorem future_is_different {W : Type} (world : ℝ → W) (now : ℝ) :
    ∀ t ∈ distinctFuture world now, world t ≠ world now := fun _ h => h.2

/-- Beliefs are part of the world's state. A time at which a truth now held by at most `ε`
is held by more than `ε` belongs to the distinctive future. -/
theorem accepted_truth_is_future {W : Type} (world : ℝ → W) (shareOf : W → ℝ) (now t ε : ℝ)
    (ht : now < t) (hnow : shareOf (world now) ≤ ε) (hlater : ε < shareOf (world t)) :
    t ∈ distinctFuture world now := by
  refine ⟨ht, fun h => ?_⟩
  rw [h] at hlater
  linarith

/-! ## Horizontal and vertical progress -/

/-- Vertical progress (0 → 1): the result is not among existing things. -/
def vertical {T : Type} (existing : Set T) (x : T) : Prop := x ∉ existing

/-- Horizontal progress (1 → n): the result copies an existing thing. -/
def horizontal {T : Type} (existing : Set T) (x : T) : Prop := x ∈ existing

theorem two_forms {T : Type} (existing : Set T) (x : T) :
    (vertical existing x ∨ horizontal existing x) ∧
      ¬(vertical existing x ∧ horizontal existing x) := by
  unfold vertical horizontal
  exact ⟨(em (x ∈ existing)).symm, fun ⟨h1, h2⟩ => h1 h2⟩

/-- We know what a result looks like when an example of it already exists. -/
def hasExemplar {T : Type} (existing : Set T) (x : T) : Prop := ∃ y ∈ existing, y = x

theorem imaginability {T : Type} (existing : Set T) (x : T) :
    (horizontal existing x → hasExemplar existing x) ∧
      (vertical existing x → ¬hasExemplar existing x) := by
  unfold horizontal vertical hasExemplar
  exact ⟨fun h => ⟨x, h, rfl⟩, fun h ⟨_, hy, hyx⟩ => h (hyx ▸ hy)⟩

inductive Device
  | typewriter
  | wordProcessor
  deriving DecidableEq

/-- A world in which one typewriter exists. -/
def typewriterWorld : Set Device := {Device.typewriter}

theorem typewriter_example :
    horizontal typewriterWorld Device.typewriter ∧ vertical typewriterWorld Device.wordProcessor := by
  simp [horizontal, vertical, typewriterWorld]

/-- What works at each place. -/
def existsSomewhere {P T : Type} (works : P → Set T) : Set T := {x | ∃ p, x ∈ works p}

/-- Globalization: make `x` work at place `q` too. -/
def globalize {P T : Type} (works : P → Set T) (x : T) (q : P) : P → Set T :=
  fun p => works p ∪ {y | y = x ∧ p = q}

theorem globalization_is_horizontal {P T : Type} (works : P → Set T) (x : T) (p q : P)
    (hx : x ∈ works p) :
    horizontal (existsSomewhere works) x ∧ x ∈ globalize works x q q :=
  ⟨⟨p, hx⟩, Set.mem_union_right _ ⟨rfl, rfl⟩⟩

/-- Technology: any new and better way of doing things. -/
def technology {T : Type} (existing : Set T) (better : T → Prop) (x : T) : Prop :=
  vertical existing x ∧ better x

inductive TechDomain
  | computing
  | energy
  deriving DecidableEq

theorem technology_beyond_computers :
    ∃ (existing : Set (TechDomain × ℕ)) (better : TechDomain × ℕ → Prop) (x : TechDomain × ℕ),
      x.1 ≠ TechDomain.computing ∧ technology existing better x :=
  ⟨{(TechDomain.computing, 0)}, fun _ => True, (TechDomain.energy, 1), by decide,
    by simp [vertical], trivial⟩

/-! ## The 2×2 of eras -/

/-- Two properties of eras occur in all four combinations. -/
def allFourCells {W : Type} (A B : W → Prop) : Prop :=
  (∃ w, A w ∧ B w) ∧ (∃ w, A w ∧ ¬B w) ∧ (∃ w, ¬A w ∧ B w) ∧ (∃ w, ¬A w ∧ ¬B w)

/-- As stated: being different modes is enough for all four combinations to be possible. -/
def differentImpliesAllCells : Prop :=
  ∀ (W : Type) (A B : W → Prop), A ≠ B → allFourCells A B

theorem differentImpliesAllCells_false : ¬differentImpliesAllCells := by
  intro h
  have hne : (fun b : Bool => b = true) ≠ (fun _ => True) := by
    intro he
    have := congrFun he false
    simp at this
  obtain ⟨-, -, -, ⟨w, -, hw⟩⟩ := h Bool _ _ hne
  exact hw trivial

inductive EraOf
  | premodern
  | from1815to1914
  | from1914to1971
  | since1971
  deriving DecidableEq

/-- Rapid technological development, as the book describes each era. -/
def rapidTech : EraOf → Bool
  | .premodern => false
  | .from1815to1914 => true
  | .from1914to1971 => true
  | .since1971 => false

/-- Rapid globalization, as the book describes each era. -/
def rapidGlobalization : EraOf → Bool
  | .premodern => false
  | .from1815to1914 => true
  | .from1914to1971 => false
  | .since1971 => true

theorem eras_fill_2x2 :
    allFourCells (fun e => rapidTech e = true) (fun e => rapidGlobalization e = true) :=
  ⟨⟨.from1815to1914, rfl, rfl⟩, ⟨.from1914to1971, rfl, by decide⟩,
    ⟨.since1971, by decide, rfl⟩, ⟨.premodern, by decide, by decide⟩⟩

inductive Sector
  | it
  | other
  deriving DecidableEq

/-- Rapid in IT, slow elsewhere: "rapid IT progress" and "limited technological development". -/
theorem rapid_but_limited :
    ∃ rapid : Sector → Bool, rapid .it = true ∧ ∃ s, rapid s = false :=
  ⟨fun | .it => true | .other => false, rfl, .other, rfl⟩

/-- `broad y`: dramatic progress outside computers and communications in year `y`. -/
def relentlessUntil1970 (broad : ℕ → Prop) : Prop := ∀ y, 1760 ≤ y → y ≤ 1970 → broad y

/-- "Only computers and communications have improved dramatically since year `m`." -/
def onlyComputersSince (broad : ℕ → Prop) (m : ℕ) : Prop := ∀ y, m ≤ y → ¬broad y

theorem midcentury_readings :
    (¬∃ broad : ℕ → Prop, relentlessUntil1970 broad ∧ onlyComputersSince broad 1950) ∧
      (∃ broad : ℕ → Prop, relentlessUntil1970 broad ∧ onlyComputersSince broad 1971) := by
  refine ⟨?_, ⟨fun y => 1760 ≤ y ∧ y ≤ 1970, fun y h1 h2 => ⟨h1, h2⟩, ?_⟩⟩
  · rintro ⟨b, hA, hB⟩
    exact hB 1960 (by norm_num) (hA 1960 (by norm_num) (by norm_num))
  · intro y hy h
    obtain ⟨-, h2⟩ := h
    omega

/-- Relative reading of "developed": a level at or above a threshold `θ`. -/
def developedRel (θ level : ℝ) : Prop := θ ≤ level

/-- "Has achieved the achievable": the level equals the frontier `F`. -/
def atFrontier (F level : ℝ) : Prop := level = F

theorem developed_readings :
    (¬∀ θ F level : ℝ, level ≤ F → developedRel θ level → atFrontier F level) ∧
      (∀ (C : Type) (level : C → ℝ) (F : ℝ) (d : C), (∀ c, level c ≤ F) →
        atFrontier F (level d) → ∀ c, level c ≤ level d) := by
  refine ⟨fun h => ?_, fun C level F d hF hd c => ?_⟩
  · have := h 0 2 1 (by norm_num) (by norm_num [developedRel])
    norm_num [atFrontier] at this
  · rw [hd]
    exact hF c

/-! ## The resource argument -/

/-- Total use of a resource when `converged` of `people` live at the rich level `uRich` and
the rest at `uPoor`, with today's tools. -/
def totalUse (people converged uRich uPoor : ℝ) : ℝ :=
  converged * uRich + (people - converged) * uPoor

/-- If convergence completes and everyone at the rich level exceeds the bound, some stage of
globalization exceeds the bound. -/
theorem globalization_unsustainable (people uRich uPoor bound : ℝ) (converged : ℕ → ℝ)
    (T : ℕ) (hdone : converged T = people) (hover : bound < people * uRich) :
    ∃ t, bound < totalUse people (converged t) uRich uPoor :=
  ⟨T, by rw [totalUse, hdone, sub_self, zero_mul, add_zero]; exact hover⟩

/-- Globalization alone is worse than neither; technology alone is no worse than neither.
Then technology alone beats globalization alone. -/
theorem tech_matters_more (wGlobOnly wNeither wTechOnly : ℝ) (hdev : wGlobOnly < wNeither)
    (hbetter : wNeither ≤ wTechOnly) : wGlobOnly < wTechOnly :=
  lt_of_lt_of_le hdev hbetter

/-- In a zero-sum society total wealth is fixed, so one person's gain is another's loss. -/
theorem zero_sum_gain_needs_loss {ι : Type} [Fintype ι] (w w' : ι → ℝ)
    (hsum : ∑ i, w' i = ∑ i, w i) (i : ι) (hi : w i < w' i) : ∃ j, w' j < w j := by
  by_contra h
  simp only [not_exists, not_lt] at h
  have : ∑ j, w j < ∑ j, w' j :=
    Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ _, hi⟩
  linarith

/-! ## Startups -/

inductive GroupSize
  | solo
  | small
  | large

/-- Negative half: new things are hard in big organizations and harder alone. -/
def negativeHalf (r : GroupSize → ℝ) : Prop := r .solo < r .large

/-- Positive half: you need other people, and staying small lets you get things done. -/
def positiveHalf (r : GroupSize → ℝ) : Prop := r .solo < r .small ∧ r .large < r .small

def smallIsBest (r : GroupSize → ℝ) : Prop := ∀ s, r s ≤ r .small

theorem why_small_groups :
    (¬∀ r : GroupSize → ℝ, negativeHalf r → smallIsBest r) ∧
      (∀ r : GroupSize → ℝ, negativeHalf r → positiveHalf r → smallIsBest r) := by
  refine ⟨fun h => ?_, fun r _ hpos s => ?_⟩
  · have := h (fun | .solo => 0 | .small => 0 | .large => 1) (by norm_num [negativeHalf]) .large
    norm_num at this
  · obtain ⟨h1, h2⟩ := hpos
    cases s
    · exact h1.le
    · exact le_refl _
    · exact h2.le

/-- `G` is a largest group among the feasible ones. -/
def largestFeasible {α : Type} (feasible : Finset α → Prop) (G : Finset α) : Prop :=
  feasible G ∧ ∀ H, feasible H → H.card ≤ G.card

/-- When each person is convinced or not on their own, the largest convincible group is
everyone convincible, so it is unique. -/
theorem individual_largest_unique {α : Type} [Fintype α] [DecidableEq α] (c : α → Prop)
    [DecidablePred c] (G : Finset α) (hG : largestFeasible (fun H => ∀ a ∈ H, c a) G) :
    G = Finset.univ.filter c := by
  have hsub : G ⊆ Finset.univ.filter c := fun a ha =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, hG.1 a ha⟩
  exact Finset.eq_of_subset_of_card_le hsub (hG.2 _ fun a ha => (Finset.mem_filter.mp ha).2)

/-- When convincing is a property of groups, two different groups can both be largest. -/
theorem startup_definition :
    (∀ (α : Type) [Fintype α] [DecidableEq α] (c : α → Prop) [DecidablePred c] (G : Finset α),
        largestFeasible (fun H => ∀ a ∈ H, c a) G → G = Finset.univ.filter c) ∧
      ¬(∀ (feasible : Finset Bool → Prop) (G H : Finset Bool),
        largestFeasible feasible G → largestFeasible feasible H → G = H) := by
  refine ⟨fun α _ _ c _ G hG => individual_largest_unique c G hG, fun h => ?_⟩
  have := h (fun G => G.card ≤ 1) {true} {false}
    ⟨by simp, fun H h => by simpa using h⟩ ⟨by simp, fun H h => by simpa using h⟩
  simp at this

/-- A contrarian plan persuades at most a share `eps` of people; if that is below the size
limit, the largest group you can convince is small. -/
theorem contrarian_plan_keeps_small (people eps size limit : ℝ)
    (hsize : size ≤ eps * people) (hlim : eps * people ≤ limit) : size ≤ limit :=
  le_trans hsize hlim

/-! ## One model for the chapter's premises -/

/-- The quantities the chapter's arguments use. -/
structure Model where
  eps : ℝ
  pro : ℝ
  con : ℝ
  debate : ℝ
  genius : ℝ
  courage : ℝ
  people : ℝ
  uRich : ℝ
  uPoor : ℝ
  bound : ℝ
  wGlobOnly : ℝ
  wNeither : ℝ
  wTechOnly : ℝ
  rSolo : ℝ
  rLarge : ℝ
  rSmall : ℝ
  startupSize : ℝ
  sizeLimit : ℝ

/-- The premises, together: the schema (all but `eps` believe x), a familiar debate, rare
insight and rarer courage, a bound that today's use fits but full convergence breaks,
devastation from globalization alone, the two halves of the startup argument, and a
contrarian plan small enough to execute. -/
def premises (m : Model) : Prop :=
  0 ≤ m.pro ∧ 0 ≤ m.con ∧ m.pro + m.con ≤ 1 ∧ 1 - m.eps ≤ m.pro ∧
  m.eps < m.debate ∧ 2 * m.debate ≤ 1 ∧
  0 ≤ m.courage ∧ m.courage < m.genius ∧ m.genius ≤ 1 ∧
  m.uPoor < m.uRich ∧ m.people * m.uPoor ≤ m.bound ∧ m.bound < m.people * m.uRich ∧
  m.wGlobOnly < m.wNeither ∧ m.wNeither ≤ m.wTechOnly ∧
  m.rSolo < m.rLarge ∧ m.rSolo < m.rSmall ∧ m.rLarge < m.rSmall ∧
  m.startupSize ≤ m.eps * m.people ∧ m.eps * m.people ≤ m.sizeLimit

theorem premises_consistent : ∃ m : Model, premises m := by
  refine ⟨⟨1 / 10, 9 / 10, 1 / 20, 2 / 5, 1 / 10, 1 / 100, 100, 10, 1, 500, -1, 0, 1, 0, 1, 2,
    5, 10⟩, ?_⟩
  norm_num [premises]

/-! ## The ledger -/

open ZeroToLean in
def ledger : List Claim := [
  { id := "ch01.contrarian-question", chapter := .ch 1, section_ := "The Challenge of the Future",
    text := "Thiel asks job candidates which important truth very few people agree with them on.",
    kind := .definition,
    reading := "A good answer is true, important, and held by at most a small share ε of people. Witness: a truth held by 5% of people when 'very few' means at most 10%, so the definition is not empty.",
    prop := ∃ agree ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ 0 < agree ∧ goodAnswer True True agree ε,
    verdict := .witnessed ⟨1 / 20, 1 / 10, by norm_num, by norm_num, by norm_num, trivial, trivial,
      by norm_num⟩ },
  { id := "ch01.intellectually-hard", chapter := .ch 1, section_ := "The Challenge of the Future",
    text := "The question is intellectually hard because what everyone learns in school is agreed upon by definition.",
    kind := .argument,
    reading := "Taught knowledge is held by a share θ above the 'very few' bound ε, so it cannot be a good answer.",
    prop := ∀ (t i : Prop) (agree θ ε : ℝ), ε < θ → θ ≤ agree → ¬goodAnswer t i agree ε,
    verdict := .proved school_not_good },
  { id := "ch01.psychologically-hard", chapter := .ch 1, section_ := "The Challenge of the Future",
    text := "The question is psychologically hard because the answer must be something the speaker knows to be unpopular.",
    kind := .argument,
    reading := "With ε below one half, a good answer is held by a minority. That the speaker knows this is assumed, not modelled.",
    prop := ∀ (t i : Prop) (agree ε : ℝ), ε < 1 / 2 → goodAnswer t i agree ε → agree < 1 / 2,
    verdict := .proved good_is_unpopular },
  { id := "ch01.courage-rarer", chapter := .ch 1, section_ := "The Challenge of the Future",
    text := "Brilliant thinking is rare, and courage is even rarer than genius.",
    kind := .empirical, reading := "An empirical ranking; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch01.needs-insight-and-courage", chapter := .ch 1, section_ := "The Challenge of the Future",
    text := "A good answer needs both the insight to find the truth and the courage to say it, so good answers are rarer than either.",
    kind := .argument,
    reading := "Insight occurs at rate g, courage at rate c < g (the book's ranking). We add that the two are independent, so the joint rate is g·c.",
    prop := ∀ g c : ℝ, 0 ≤ c → g ≤ 1 → c < g → g * c ≤ c ∧ g * c < g,
    verdict := .proved genius_and_courage,
    note := "Independence is our assumption; the book only ranks the two rates. Without it, the joint rate is still at most the smaller rate." },
  { id := "ch01.bad-answers-popular", chapter := .ch 1, section_ := "The Challenge of the Future",
    text := "Answers like 'our schools are broken' or 'America is exceptional' are bad: they may be true, but many people already agree.",
    kind := .argument,
    reading := "'Many people already agree' read as at least half of people, and 'very few' as a share ε below half. Then the answer fails the 'very few' condition whatever its truth.",
    prop := ∀ (t i : Prop) (agree ε : ℝ), ε < 1 / 2 → 1 / 2 ≤ agree → ¬goodAnswer t i agree ε,
    verdict := .proved fun t i agree ε hε hmany => popular_not_good t i agree ε (by linarith) },
  { id := "ch01.bad-answer-debate", chapter := .ch 1, section_ := "The Challenge of the Future",
    text := "'There is no God' is a bad answer because it only takes one side in a familiar debate.",
    kind := .argument,
    reading := "A familiar debate: each side is held by a share δ above ε. Then neither side is a good answer.",
    prop := ∀ (t i : Prop) (s : OpinionSplit) (δ ε : ℝ), ε < δ → δ ≤ s.pro → δ ≤ s.con →
      ¬goodAnswer t i s.pro ε ∧ ¬goodAnswer t i s.con ε,
    verdict := .proved debate_side_not_good },
  { id := "ch01.good-answer-form", chapter := .ch 1, section_ := "The Challenge of the Future",
    text := "A good answer takes the form: most people believe x, but the truth is the opposite of x.",
    kind := .framework,
    reading := "'Opposite' is read as the negation; nobody holds both x and its negation. We test 'most' as 'all but ε' and as 'more than half', and test whether every good answer has this form.",
    prop := (∀ (s : OpinionSplit) (ε : ℝ), 1 - ε ≤ s.pro → s.con ≤ ε) ∧
      (∀ s : OpinionSplit, 1 / 2 < s.pro → s.con < 1 / 2) ∧
      (noOpinion.con ≤ 0 ∧ ¬(1 / 2 < noOpinion.pro)),
    verdict := .proved ⟨schema_gives_few, schema_weak, schema_not_necessary⟩,
    note := "The schema guarantees 'very few agree' only when 'most' means nearly everyone; with a bare majority it guarantees only a minority. It is a sufficient form, not a necessary one: a truth nobody has yet considered has very few believers and no majority against it." },
  { id := "ch01.answer-spreads", chapter := .ch 1, section_ := "The Challenge of the Future",
    text := "Test: does the contrarian question defeat its own answers once they spread, as Thiel's own answer spread through this book?",
    kind := .argument,
    reading := "Agreement is indexed by time, and an answer is judged at the time it is given. A model shows an answer that is good when given and not good once it has spread.",
    prop := (∀ (t i : Prop) (agree : ℕ → ℝ) (ε : ℝ) (k : ℕ), ε < agree k → ¬goodAnswer t i (agree k) ε) ∧
      ∃ agree : ℕ → ℝ, goodAnswer True True (agree 0) (1 / 10) ∧ ¬goodAnswer True True (agree 1) (1 / 10),
    verdict := .witnessed ⟨spread_ends_contrarian, good_then_not⟩,
    note := "Not self-defeating: an answer can be good when given and stop being good once it persuades people. Contrarian status is time-bound, so a published answer, Thiel's included, expires as it succeeds." },
  { id := "ch01.future-minimal", chapter := .ch 1, section_ := "The Challenge of the Future",
    text := "In the most minimal sense, the future is the set of all moments yet to come.",
    kind := .definition,
    reading := "Recorded as an assumption (a definition): time is ℝ and the minimal future after `now` is every later time. That the distinctive future is part of it (distinct_sub_minimal) holds by construction.",
    prop := True, verdict := .premise },
  { id := "ch01.future-distinctive", chapter := .ch 1, section_ := "The Challenge of the Future",
    text := "What makes the future matter is that the world will look different; if nothing changes for 100 years, the future is over 100 years away.",
    kind := .definition,
    reading := "The distinctive future is the set of later times at which the world's state differs from today's.",
    prop := ∀ (W : Type) (world : ℝ → W) (now : ℝ),
      (∀ t, now ≤ t → t ≤ now + 100 → world t = world now) →
      ∀ t ∈ distinctFuture world now, now + 100 < t,
    verdict := .proved fun _ world now h => static_century world now h },
  { id := "ch01.future-near", chapter := .ch 1, section_ := "The Challenge of the Future",
    text := "If things change radically in the next decade, the future is nearly at hand.",
    kind := .argument,
    reading := "The future 'arrives' at the first moment of the distinctive future (its infimum). A change within ten years makes it arrive within ten years.",
    prop := ∀ (W : Type) (world : ℝ → W) (now : ℝ),
      (∃ t, now < t ∧ t ≤ now + 10 ∧ world t ≠ world now) → futureArrives world now ≤ now + 10,
    verdict := .proved fun _ world now h => future_within_decade world now h },
  { id := "ch01.future-different", chapter := .ch 1, section_ := "The Challenge of the Future",
    text := "No one can predict the future exactly, but we know it is going to be different.",
    kind := .argument,
    reading := "Recorded as an assumption: some later moment will differ from today. In the distinctive sense every future moment differs from today by definition (future_is_different), which tells us nothing.",
    prop := True, verdict := .premise,
    note := "The substantive claim is that such a moment exists at all; the book asserts it." },
  { id := "ch01.future-rooted", chapter := .ch 1, section_ := "The Challenge of the Future",
    text := "The future must be rooted in today's world.",
    kind := .empirical, reading := "A claim of causal continuity; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch01.answers-see-future", chapter := .ch 1, section_ := "The Challenge of the Future",
    text := "Most answers to the contrarian question are ways of seeing the present; good answers come as close as we can to looking into the future.",
    kind := .argument,
    reading := "Beliefs are part of the world's state. A time at which a truth now held by at most ε is held by more than ε differs from today, so it is in the distinctive future.",
    prop := ∀ (W : Type) (world : ℝ → W) (shareOf : W → ℝ) (now t ε : ℝ), now < t →
      shareOf (world now) ≤ ε → ε < shareOf (world t) → t ∈ distinctFuture world now,
    verdict := .proved fun _ world shareOf now t ε => accepted_truth_is_future world shareOf now t ε,
    note := "Valid. It also shows that an answer stops being contrarian exactly when the future it points to arrives (see ch01.answer-spreads)." },
  { id := "ch01.two-forms", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "Progress takes one of two forms: horizontal, copying what works (1 to n), or vertical, doing new things (0 to 1).",
    kind := .framework,
    reading := "Recorded as an assumption (a definition): a result is vertical when it is not among existing things and horizontal when it is. The two forms split every result by construction (two_forms), a tautology, so nothing is proved.",
    prop := True, verdict := .premise,
    note := "The hard part, deciding how new is new, is left to judgement." },
  { id := "ch01.horizontal-easier", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "Horizontal progress is easy to imagine because we know what it looks like; vertical progress is hard because nobody has done it before.",
    kind := .argument,
    reading := "Recorded as an assumption. With 'easy to imagine' read as 'an example exists', the claim holds by definition (imaginability), since 'new' already means that no example exists.",
    prop := True, verdict := .premise },
  { id := "ch01.typewriter", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "Building 100 typewriters from one is horizontal progress; building a word processor from a typewriter is vertical.",
    kind := .framework,
    reading := "A model: a world in which only the typewriter exists. The book's two examples fit the definitions.",
    prop := horizontal typewriterWorld Device.typewriter ∧ vertical typewriterWorld Device.wordProcessor,
    verdict := .witnessed typewriter_example },
  { id := "ch01.globalization-horizontal", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "At the macro level, horizontal progress is globalization: making what works somewhere work everywhere.",
    kind := .definition,
    reading := "Recorded as an assumption (a definition): places each have a set of things that work, and globalization adds to a place something that already works at another. That such a step is horizontal (globalization_is_horizontal) holds by construction.",
    prop := True, verdict := .premise },
  { id := "ch01.china-paradigm", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "China is the model case of globalization, copying railroads, air conditioning and even whole cities from the developed world.",
    kind := .empirical, reading := "A description of China's development; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch01.china-copies", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "China's 20-year plan is to become like the United States is today; skipping steps, such as going straight to wireless, is still copying.",
    kind := .argument,
    reading := "The plan is a sublist of the path the developed world took; every step on that path already exists.",
    prop := ∀ (T : Type) (existing : Set T) (path plan : List T), plan.Sublist path →
      (∀ x ∈ path, x ∈ existing) → ∀ x ∈ plan, horizontal existing x,
    verdict := .proved fun _ _ _ _ hsub h x hx => h x (hsub.subset hx) },
  { id := "ch01.technology-vertical", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "The word for vertical progress is technology: any new and better way of doing things, not only computers.",
    kind := .definition,
    reading := "Technology = vertical and better, so every technology is vertical by definition. Nothing in the definition mentions a domain; a model with a non-computing technology shows it is possible.",
    prop := (∀ (T : Type) (existing : Set T) (better : T → Prop) (x : T),
        technology existing better x → vertical existing x) ∧
      ∃ (existing : Set (TechDomain × ℕ)) (better : TechDomain × ℕ → Prop) (x : TechDomain × ℕ),
        x.1 ≠ TechDomain.computing ∧ technology existing better x,
    verdict := .witnessed ⟨fun _ _ _ _ h => h.1, technology_beyond_computers⟩,
    note := "Consistent with the Preface's 'more with less': this definition adds newness to betterness." },
  { id := "ch01.silicon-valley-capital", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "Rapid progress in information technology made Silicon Valley the capital of 'technology' in general.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch01.two-by-two", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "Because globalization and technology are different modes of progress, we can have both, either, or neither: both in 1815–1914, technology only from 1914 to 1971, mostly globalization since 1971.",
    kind := .framework,
    reading := "As stated: any two different properties can occur in all four combinations. Repaired: the book's eras fill the cells, with the static premodern societies described later in the chapter as 'neither'.",
    prop := differentImpliesAllCells,
    verdict := .repaired
      (allFourCells (fun e => rapidTech e = true) (fun e => rapidGlobalization e = true))
      differentImpliesAllCells_false eras_fill_2x2,
    flaw := some .nonSequitur, minor := true,
    note := "Minor. Being different does not make the two modes independent, but the eras fill three cells and premodern stasis supplies 'neither'." },
  { id := "ch01.it-rapid-but-limited", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "Since 1971 technological development has been limited and mostly confined to IT, yet IT itself has progressed rapidly.",
    kind := .argument,
    reading := "'Limited' is read as narrow: rapid in one sector, slow in the others. A two-sector model shows both statements can hold.",
    prop := ∃ rapid : Sector → Bool, rapid .it = true ∧ ∃ s, rapid s = false,
    verdict := .witnessed rapid_but_limited,
    note := "Looks contradictory but is not: one statement is about breadth, the other about speed in one sector." },
  { id := "ch01.convergence-expected", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "The age of globalization makes it easy to imagine that the coming decades will bring more convergence and sameness.",
    kind := .empirical, reading := "A claim about prevailing belief; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch01.developed-language", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "Calling nations 'developed' and 'developing' implies that the developed world has achieved the achievable and poorer nations only need to catch up.",
    kind := .argument,
    reading := "Relative reading: 'developed' means a level above a threshold. Absolute reading: it means the level is the frontier of the achievable.",
    prop := (¬∀ θ F level : ℝ, level ≤ F → developedRel θ level → atFrontier F level) ∧
      (∀ (C : Type) (level : C → ℝ) (F : ℝ) (d : C), (∀ c, level c ≤ F) →
        atFrontier F (level d) → ∀ c, level c ≤ level d),
    verdict := .proved developed_readings,
    note := "The implication holds only on the absolute reading. On the usual relative reading it does not, so the point is about what the words suggest, which is how the book first puts it, not what they entail." },
  { id := "ch01.thiel-answer", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "Thiel's own answer: most people think globalization will define the future, but technology matters more.",
    kind := .framework,
    reading := "x is 'globalization matters more than technology' (g > t); the answer is t > g.",
    prop := (∀ g t : ℝ, t > g → ¬(g > t)) ∧ ¬∀ g t : ℝ, ¬(g > t) → t > g,
    verdict := .proved ⟨fun _ _ h h' => lt_asymm h h', fun h => lt_irrefl 0 (h 0 0 (lt_irrefl 0))⟩,
    note := "The answer fits the schema: it implies not-x. It is stronger than the negation, since both can be false when the two matter equally." },
  { id := "ch01.china-pollution", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "Without technological change, if China doubles its energy production over two decades, it also doubles its air pollution.",
    kind := .argument,
    reading := "No technological change means fixed pollution per unit of energy, k: pollution is k times energy.",
    prop := ∀ (k E : ℝ) (pollution : ℝ → ℝ), (∀ e, pollution e = k * e) →
      pollution (2 * E) = 2 * pollution E,
    verdict := .proved fun k E pollution h => by rw [h, h]; ring,
    note := "Valid. All the content is in the premise that pollution per unit of energy stays fixed without new technology." },
  { id := "ch01.india-households", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "If all of India's hundreds of millions of households lived as Americans do with today's tools, the result would be environmentally catastrophic.",
    kind := .empirical,
    reading := "Recorded as the premise that full convergence at today's per-person use exceeds the environmental bound.",
    prop := True, verdict := .premise },
  { id := "ch01.globalization-unsustainable", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "In a world of scarce resources, globalization without new technology is unsustainable.",
    kind := .argument,
    reading := "Use = people at the rich level × rich use + the rest × poor use, with per-person use fixed (no new technology). Globalization raises the converged count until everyone converges. 'Scarce' = the bound is below everyone at the rich level (the India premise).",
    prop := ∀ (people uRich uPoor bound : ℝ) (converged : ℕ → ℝ) (T : ℕ), converged T = people →
      bound < people * uRich → ∃ t, bound < totalUse people (converged t) uRich uPoor,
    verdict := .proved globalization_unsustainable,
    note := "Valid. 'Scarce' must mean too scarce for everyone at today's rich-world use; a merely finite bound would not do. The conclusion is about completed convergence: partial globalization can stay under the bound." },
  { id := "ch01.technology-matters-more", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "Spreading old ways of creating wealth brings devastation, not riches, so technology matters more than globalization.",
    kind := .argument,
    reading := "'Matters more': technology without globalization beats globalization without technology. Premises: globalization alone is worse than neither (devastation); technology alone is no worse than neither (technology is better by definition).",
    prop := ∀ wGlobOnly wNeither wTechOnly : ℝ, wGlobOnly < wNeither → wNeither ≤ wTechOnly →
      wGlobOnly < wTechOnly,
    verdict := .proved tech_matters_more },
  { id := "ch01.tech-not-automatic", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "New technology has never been an automatic feature of history.",
    kind := .empirical, reading := "A historical claim; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch01.zero-sum-ancestors", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "Our ancestors lived in static, zero-sum societies where success meant seizing things from others.",
    kind := .definition,
    reading := "Zero-sum: total wealth is the same before and after. Then anyone's gain is matched by someone's loss.",
    prop := ∀ (ι : Type) [Fintype ι] (w w' : ι → ℝ), ∑ i, w' i = ∑ i, w i →
      ∀ i, w i < w' i → ∃ j, w' j < w j,
    verdict := .proved fun _ _ w w' hsum i hi => zero_sum_gain_needs_loss w w' hsum i hi },
  { id := "ch01.relentless-progress", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "After 10,000 years of fitful advance, the modern world saw relentless technological progress from the steam engine in the 1760s to about 1970.",
    kind := .empirical, reading := "A historical claim; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch01.richer-society", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "As a result we inherited a society richer than any earlier generation could have imagined, except our parents' and grandparents'.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch01.sixties-expectations", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "In the late 1960s people expected a four-day workweek, energy too cheap to meter and vacations on the moon; none of it happened.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch01.only-computers-improved", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "Our surroundings are strangely old: only computers and communications have improved dramatically since midcentury.",
    kind := .argument,
    reading := "Checked against 'relentless progress until about 1970'. Literal: 'midcentury' = 1950. Loose: 'midcentury' = the end of relentless progress, about 1970.",
    prop := (¬∃ broad : ℕ → Prop, relentlessUntil1970 broad ∧ onlyComputersSince broad 1950) ∧
      (∃ broad : ℕ → Prop, relentlessUntil1970 broad ∧ onlyComputersSince broad 1971),
    verdict := .witnessed midcentury_readings,
    note := "Taken literally, 'since 1950' clashes with broad relentless progress until 1970 (any year in between breaks it). With 'midcentury' read loosely as about 1970, the two statements fit; we take the loose reading." },
  { id := "ch01.wrong-to-expect", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "Our parents were right to imagine a better future and wrong only to expect it to come automatically.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch01.our-challenge", chapter := .ch 1, section_ := "Zero to One: The Future of Progress",
    text := "Our challenge is both to imagine and to create the technologies that can make the 21st century better than the 20th.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch01.tech-from-startups", chapter := .ch 1, section_ := "Startup Thinking",
    text := "New technology tends to come from new ventures: small groups bound by a mission, from the Founding Fathers to the Royal Society to Fairchild's 'traitorous eight'.",
    kind := .empirical,
    reading := "Recorded as an empirical premise. The three examples are read as illustrations, not as evidence.",
    prop := True, verdict := .premise,
    note := "If the examples were offered as proof, they would show only successes; they cannot establish that small groups succeed more often than large ones." },
  { id := "ch01.why-small-groups", chapter := .ch 1, section_ := "Startup Thinking",
    text := "The easy explanation is negative: new things are hard in big organizations and harder alone; startups work with others but stay small enough to get things done.",
    kind := .argument,
    reading := "r(size) is the chance a group of that size creates something new. Negative half: r(solo) < r(large). Positive half: r(small) exceeds both.",
    prop := (¬∀ r : GroupSize → ℝ, negativeHalf r → smallIsBest r) ∧
      (∀ r : GroupSize → ℝ, negativeHalf r → positiveHalf r → smallIsBest r),
    verdict := .proved why_small_groups,
    note := "The negative half alone does not single out small groups; the positive principle in the same paragraph carries the conclusion. With both, the argument is valid." },
  { id := "ch01.signaling", chapter := .ch 1, section_ := "Startup Thinking",
    text := "In the most dysfunctional organizations, signaling work pays better than doing it; if that describes your company, quit.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch01.lone-genius", chapter := .ch 1, section_ := "Startup Thinking",
    text := "A lone genius might create a classic work of art or literature, but never an entire industry.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch01.startup-definition", chapter := .ch 1, section_ := "Startup Thinking",
    text := "A startup is the largest group of people you can convince of a plan to build a different future.",
    kind := .definition,
    reading := "If each person is convinced or not on their own, the largest group is everyone convincible and is unique. If convincing is a property of groups, a counter-model has two different largest groups.",
    prop := (∀ (α : Type) [Fintype α] [DecidableEq α] (c : α → Prop) [DecidablePred c] (G : Finset α),
        largestFeasible (fun H => ∀ a ∈ H, c a) G → G = Finset.univ.filter c) ∧
      ¬(∀ (feasible : Finset Bool → Prop) (G H : Finset Bool),
        largestFeasible feasible G → largestFeasible feasible H → G = H),
    verdict := .proved startup_definition,
    note := "Well defined when persuasion is person by person; otherwise 'the' largest group need not be unique." },
  { id := "ch01.startup-stays-small", chapter := .ch 1, section_ := "Startup Thinking",
    text := "A startup is the largest group you can convince, yet it must stay small enough to get things done.",
    kind := .argument,
    reading := "A plan for a different future is contrarian, so at most a share ε of people accept it; if ε × population is below the size limit, the largest convincible group is small.",
    prop := ∀ people eps size limit : ℝ, size ≤ eps * people → eps * people ≤ limit → size ≤ limit,
    verdict := .proved contrarian_plan_keeps_small,
    note := "Looks like a tension ('largest' against 'small'). The contrarian question reconciles it: few people accept a plan for a different future. For a popular plan the two would pull apart." },
  { id := "ch01.space-to-think", chapter := .ch 1, section_ := "Startup Thinking",
    text := "A new company's main strength is new thinking; small size gives room to think, which matters even more than nimbleness.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch01.exercise-in-thinking", chapter := .ch 1, section_ := "Startup Thinking",
    text := "The book is an exercise in thinking, not a manual, because a startup must question received ideas and rethink business from scratch.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "Consistent with the Preface's claim that no formula for success can exist." },
  { id := "ch01.consistent", chapter := .ch 1, section_ := "Startup Thinking",
    text := "The chapter's premises can all hold together.",
    kind := .argument,
    reading := "One model: 90% believe x and 5% its opposite with ε = 10%; a 40/40 debate; insight 10%, courage 1%; 100 people using 1 unit today, 10 at the rich level, bound 500; globalization alone worth −1, neither 0, technology alone 1; success rates solo 0, large 1, small 2; a 5-person startup with a limit of 10.",
    prop := ∃ m : Model, premises m,
    verdict := .witnessed premises_consistent }
]

end ZeroToLean.Ch01
