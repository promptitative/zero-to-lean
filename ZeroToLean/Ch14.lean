import Mathlib
import ZeroToLean.Core

/-!
# Chapter 14: The Founder's Paradox

Concepts: PayPal's six founders; founders as extreme people whose traits look like opposites
held at once (rich and poor, insider and outsider, famous and infamous); the "inverse normal
distribution" of founder traits; nature, nurture and exaggeration feeding each other;
founders as kings and scapegoats (Girard); celebrities as American royalty; Jobs's return
to Apple; and the lessons for business and for founders.

The checks that matter most: whether "opposite traits at once" is a contradiction (it is,
in one respect; it is not, once each trait has its respect, time or observer), whether the
U-shaped plot shows what the text says it shows, the king/god chiasmus, and what one case
(Jobs) can establish.
-/

namespace ZeroToLean.Ch14

/-! ## PayPal's six founders -/

inductive Founder
  | thiel | levchin | nosek | pan | simmons | howery
  deriving DecidableEq, Repr

def six : List Founder := [.thiel, .levchin, .nosek, .pan, .simmons, .howery]

def count (p : Founder → Bool) : ℕ := (six.filter p).length

/-- The three the book names as having escaped communist countries. -/
def escapedCommunism : Founder → Bool
  | .pan | .nosek | .levchin => true
  | _ => false

theorem paypal_counts :
    six.length = 6 ∧ six.Nodup ∧ count escapedCommunism = 3 ∧ 3 ≤ 4 ∧ 4 ≤ 6 ∧ 5 ≤ 6 := by
  decide

/-- Four born abroad, the three escapees among them, and Simmons and Howery grew up in
America: the fourth must be the narrator. -/
theorem fourth_abroad_is_thiel (abroad : Founder → Bool) (h4 : count abroad = 4)
    (hesc : ∀ f, escapedCommunism f = true → abroad f = true)
    (hs : abroad .simmons = false) (hh : abroad .howery = false) : abroad .thiel = true := by
  have hp := hesc .pan rfl
  have hn := hesc .nosek rfl
  have hl := hesc .levchin rfl
  cases ht : abroad .thiel
  · simp [count, six, ht, hp, hn, hl, hs, hh] at h4
  · rfl

/-- If the most normal member of a group is not fully normal, nobody in it is. -/
theorem most_normal_unusual {F : Type} (normality : F → ℝ) (ken : F) (θ : ℝ)
    (hmost : ∀ f, normality f ≤ normality ken) (hken : normality ken < θ) :
    ∀ f, normality f < θ :=
  fun f => lt_of_le_of_lt (hmost f) hken

/-! ## More powerful and more dangerous -/

/-- Mean and variance of a two-outcome bet: `hi` with probability `p`, else `lo`. -/
def mean2 (p hi lo : ℝ) : ℝ := p * hi + (1 - p) * lo
def var2 (p hi lo : ℝ) : ℝ := p * (1 - p) * (hi - lo) ^ 2

theorem powerful_and_dangerous : ∃ pf hf lf pm hm lm : ℝ,
    mean2 pm hm lm < mean2 pf hf lf ∧ var2 pm hm lm < var2 pf hf lf ∧ lf < lm :=
  ⟨1/2, 10, -2, 1/2, 2, 0, by norm_num [mean2, var2]⟩

/-! ## The difference engine: shapes on a five-point trait scale -/

/-- A distribution over a five-point trait scale (0 and 4 are the two extremes). -/
abbrev Dist := Fin 5 → ℚ

def tails (d : Dist) : ℚ := d 0 + d 4
def middle (d : Dist) : ℚ := d 1 + d 2 + d 3

def bell : Dist := ![1/16, 4/16, 6/16, 4/16, 1/16]
def fat : Dist := ![2/14, 3/14, 4/14, 3/14, 2/14]
/-- The bell turned upside down: 6 − (1, 4, 6, 4, 1), normalized. -/
def inverted : Dist := ![5/14, 2/14, 0, 2/14, 5/14]

theorem shapes :
    tails bell < middle bell ∧ tails bell < tails fat ∧ tails fat < middle fat ∧
      middle inverted < tails inverted := by
  norm_num [tails, middle, bell, fat, inverted]

/-! ### Does the U-shaped plot show opposite traits held at once?

The plot the text describes, like the two before it, puts each founder at one point. A
U-shaped plot of people says founders sit at one extreme or the other; it cannot put any one
founder at both. Plot one point per founder *per respect* and it can. -/

def uShaped (pts : List (Fin 5)) : Prop := (∀ x ∈ pts, x = 0 ∨ x = 4) ∧ 0 ∈ pts ∧ 4 ∈ pts

def atBothEnds (x : Fin 5) : Prop := x = 0 ∧ x = 4

def uShapeShowsSimultaneity : Prop :=
  ∀ pts : List (Fin 5), uShaped pts → ∃ x ∈ pts, atBothEnds x

theorem uShape_refuted : ¬uShapeShowsSimultaneity := by
  intro h
  obtain ⟨x, _, h0, h4⟩ := h [0, 4] (by unfold uShaped; decide)
  rw [h0] at h4
  exact absurd h4 (by decide)

def perRespectPlot (fs : List (Fin 5 × Fin 5)) : List (Fin 5) := fs.flatMap fun f => [f.1, f.2]

def uShapePerRespect : Prop :=
  ∃ fs : List (Fin 5 × Fin 5), fs ≠ [] ∧ (∀ f ∈ fs, f.1 = 0 ∧ f.2 = 4) ∧ uShaped (perRespectPlot fs)

theorem uShape_per_respect : uShapePerRespect :=
  ⟨[(0, 4), (0, 4)], by simp, by decide, by unfold uShaped perRespectPlot; decide⟩

/-! ### Opposite traits: one respect, or several -/

inductive WealthKind
  | cash | paper
  deriving DecidableEq

def richIn (w : WealthKind → ℝ) (k : WealthKind) : Prop := 1000000 ≤ w k

def cashPoorPaperRich : WealthKind → ℝ
  | .cash => 1000
  | .paper => 2000000

/-- In one respect a trait and its opposite cannot both hold; across two respects they can. -/
def oppositesClaim : Prop :=
  (∀ (X : Type) (P : X → Prop) (x : X), ¬(P x ∧ ¬P x)) ∧
    ∃ w : WealthKind → ℝ, richIn w .paper ∧ ¬richIn w .cash

theorem opposites : oppositesClaim :=
  ⟨fun _ _ _ h => h.2 h.1, cashPoorPaperRich, by norm_num [richIn, cashPoorPaperRich],
    by norm_num [richIn, cashPoorPaperRich]⟩

/-- Charisma that alternates with time. -/
theorem oscillates : ∃ charming : ℕ → Bool, ∀ t, charming (t + 1) = !charming t :=
  ⟨fun t => !t.bodd, fun t => by simp [Nat.bodd_succ]⟩

/-- Fame and infamy: the same person judged by two observers. -/
theorem fame_and_infamy : ∃ opinion : Bool → ℤ, 0 < opinion true ∧ opinion false < 0 :=
  ⟨fun b => if b then 1 else -1, by norm_num, by norm_num⟩

/-- Insider and outsider: a member of some circle and not of another. -/
def insiderOutsider {G : Type} (member : G → Prop) : Prop := (∃ g, member g) ∧ ∃ g, ¬member g

inductive Circle
  | establishment | campus
  deriving DecidableEq

/-- Gates: the world's wealthiest insider, and a dropout outside the campus. -/
def gatesIn : Circle → Prop
  | .establishment => True
  | .campus => False

theorem gates_insider_outsider : insiderOutsider gatesIn :=
  ⟨⟨.establishment, trivial⟩, ⟨.campus, id⟩⟩

/-! ### Where the traits come from -/

/-- Visible extremeness grows when the effects feed each other at a positive rate. -/
theorem feedback_grows (e : ℕ → ℝ) (k : ℝ) (hk : 0 < k) (h0 : 0 < e 0)
    (h : ∀ n, e (n + 1) = e n * (1 + k)) : StrictMono e := by
  have hpos : ∀ n, 0 < e n := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => rw [h n]; positivity
  exact strictMono_nat_of_lt_succ fun n => by rw [h n]; nlinarith [mul_pos (hpos n) hk]

structure Persona where
  innate : ℝ
  cultivated : ℝ

def seen (p : Persona) : ℝ := p.innate + p.cultivated

/-- What the public sees does not fix how much is innate: "it's hard to tell, maybe both". -/
theorem branson_unidentified : ∃ p q : Persona,
    seen p = seen q ∧ p.innate ≠ q.innate ∧ 0 < p.innate ∧ 0 < p.cultivated :=
  ⟨⟨1, 2⟩, ⟨2, 1⟩, by norm_num [seen], by norm_num, by norm_num, by norm_num⟩

/-- Parker's insider status by year: outsider, center, outsider, center, outsider. -/
def parkerArc : Prop :=
  ∃ inside : ℕ → Bool, inside 1996 = false ∧ inside 1999 = true ∧
    inside 2001 = false ∧ inside 2004 = true ∧ inside 2005 = false

theorem parker_arc : parkerArc :=
  ⟨fun y => y == 1999 || y == 2004, rfl, rfl, rfl, rfl, rfl⟩

structure Star where
  bornWithLook : Bool
  unusual : Bool
  unusualFromBirth : Bool

/-- Gaga: the look is manufactured and she is unusual; whether the unusualness is inborn is
left open by the premises, so "perhaps born that way" is all that follows. -/
def gagaClaim : Prop :=
  (∃ g : Star, g.bornWithLook = false ∧ g.unusual = true ∧ g.unusualFromBirth = true) ∧
    ∃ g : Star, g.bornWithLook = false ∧ g.unusual = true ∧ g.unusualFromBirth = false

theorem gaga_both : gagaClaim :=
  ⟨⟨⟨false, true, true⟩, rfl, rfl, rfl⟩, ⟨⟨false, true, false⟩, rfl, rfl, rfl⟩⟩

/-! ## Where kings come from -/

inductive Law
  | wall | noKilling
  deriving DecidableEq

def romulusClaim : Prop :=
  ∃ made broke : Law → Bool, made .wall = true ∧ broke .noKilling = true ∧
    ∀ l, ¬(made l = true ∧ broke l = true)

theorem romulus_maker_breaker : romulusClaim :=
  ⟨fun l => l == .wall, fun l => l == .noKilling, rfl, rfl, fun l => by cases l <;> decide⟩

structure Member where
  /-- Power to stop one's own victimization. -/
  resist : ℝ
  /-- Power to end the community's conflict. -/
  defuse : ℝ

/-- Weakest and most powerful in one measure is impossible; in two measures it is not. -/
def scapegoatClaim : Prop :=
  (∀ (others : List ℝ) (s : ℝ), others ≠ [] →
      ¬((∀ m ∈ others, s < m) ∧ ∀ m ∈ others, m < s)) ∧
    ∃ (others : List Member) (s : Member), others ≠ [] ∧
      (∀ m ∈ others, s.resist < m.resist) ∧ ∀ m ∈ others, m.defuse < s.defuse

theorem scapegoat_both : scapegoatClaim := by
  refine ⟨fun others s hne ⟨h1, h2⟩ => ?_, [⟨1, 0⟩], ⟨0, 1⟩, by simp, by norm_num, by norm_num⟩
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil others hne
  exact lt_asymm (h1 m hm) (h2 m hm)

/-- Untensed: every king a living god, every god a murdered king, and nobody both living and
murdered. Then there are no kings. -/
theorem untensed_no_kings {X : Type} (King God Living Murdered : X → Prop)
    (h1 : ∀ x, King x → God x ∧ Living x) (h2 : ∀ x, God x → King x ∧ Murdered x)
    (hex : ∀ x, ¬(Living x ∧ Murdered x)) : ∀ x, ¬King x := by
  intro x hk
  obtain ⟨hg, hl⟩ := h1 x hk
  exact hex x ⟨hl, (h2 x hg).2⟩

/-- Tensed: a king is a living god now and is murdered later. -/
def tensedChiasmus {X : Type} (King God Living Murdered : X → ℕ → Prop) : Prop :=
  (∀ x t, King x t → God x t ∧ Living x t) ∧
  (∀ x t, God x t → King x t ∧ ∃ t', t ≤ t' ∧ Murdered x t') ∧
  (∀ x t, ¬(Living x t ∧ Murdered x t))

def chiasmusClaim : Prop :=
  (∀ (X : Type) (King God Living Murdered : X → Prop),
      (∀ x, King x → God x ∧ Living x) → (∀ x, God x → King x ∧ Murdered x) →
      (∀ x, ¬(Living x ∧ Murdered x)) → ∀ x, ¬King x) ∧
    ∃ King God Living Murdered : Unit → ℕ → Prop,
      tensedChiasmus King God Living Murdered ∧ King () 0

theorem chiasmus : chiasmusClaim := by
  refine ⟨fun _ K G L M h1 h2 hex => untensed_no_kings K G L M h1 h2 hex,
    fun _ t => t = 0, fun _ t => t = 0, fun _ t => t = 0, fun _ t => t = 1, ⟨?_, ?_, ?_⟩, rfl⟩
  · intro _ t h; exact ⟨h, h⟩
  · intro _ t h; exact ⟨h, 1, by omega, rfl⟩
  · intro _ t ⟨h1, h2⟩; omega

/-! ## American royalty -/

structure Musician where
  deathAge : ℕ
  immortal : Bool

def diedEarly (m : Musician) : Bool := decide (m.deathAge ≤ 27)

/-- "The only way to be a rock god forever is to die an early death." -/
def onlyWay (ms : List Musician) : Prop := ∀ m ∈ ms, m.immortal = true → diedEarly m = true

/-- Joplin, Hendrix, Morrison, Cobain, Winehouse. -/
def club : List Musician := [⟨27, true⟩, ⟨27, true⟩, ⟨27, true⟩, ⟨27, true⟩, ⟨27, true⟩]

def clubClaim : Prop := onlyWay club ∧ ∃ ms, (∀ m ∈ club, m ∈ ms) ∧ ¬onlyWay ms

theorem club_cases : clubClaim := by
  refine ⟨by unfold onlyWay; decide, club ++ [⟨80, true⟩], fun m hm => List.mem_append_left _ hm, ?_⟩
  intro h
  have := h ⟨80, true⟩ (by simp) rfl
  exact absurd this (by decide)

/-! ## The return of the king -/

structure Style where
  artist : Bool
  closed : Bool
  productFirst : Bool
  insiderOutsider : Bool

def jobs : Style := ⟨true, true, true, true⟩
def gates : Style := ⟨false, false, false, true⟩

theorem opposites_alike :
    jobs.artist ≠ gates.artist ∧ jobs.closed ≠ gates.closed ∧
      jobs.productFirst ≠ gates.productFirst ∧ jobs.insiderOutsider = gates.insiderOutsider := by
  decide

/-- Situations a company can face and approaches its leaders can take, both numbered;
`value s a` says approach `a` creates new value in situation `s`. A formula is a rule that picks
an approach for every situation and always creates new value. -/
def hasFormula (value : ℕ → ℕ → Prop) : Prop := ∃ rule : ℕ → ℕ, ∀ s, value s (rule s)

/-- The Apple record: in Apple's 1997 situation (0), the professionals' approach (0) created no
new value and Jobs's approach (1) did. -/
def appleRecord (value : ℕ → ℕ → Prop) : Prop := ¬value 0 0 ∧ value 0 1

/-- As read: the Apple record shows that no formula for creating new value exists. -/
def appleShowsNoFormula : Prop := ∀ value, appleRecord value → ¬hasFormula value

theorem apple_not_general : ¬appleShowsNoFormula := fun h =>
  h (fun _ a => a = 1) ⟨fun h0 => absurd (h0 : (0 : ℕ) = 1) (by decide), rfl⟩
    ⟨fun _ => 1, fun _ => rfl⟩

/-- What the record does show: no rule that does what the professionals did at Apple is a
formula, so Jobs's approach was needed there. -/
def jobsIrreplaceableAtApple : Prop :=
  ∀ value, appleRecord value → ∀ rule : ℕ → ℕ, rule 0 = 0 → ¬∀ s, value s (rule s)

theorem jobs_irreplaceable : jobsIrreplaceableAtApple := by
  intro value ⟨h0, _⟩ rule hr hall
  have h := hall 0
  rw [hr] at h
  exact h0 h

/-- A test can be sufficient for success, and passable, while no known procedure outputs a
plan that passes it. The seven questions (Chapter 13) are such a test, not a formula. -/
def testNotFormula : Prop :=
  ∃ (passes succeeds : ℕ → Prop) (known : Set (Unit → ℕ)),
    (∀ x, passes x → succeeds x) ∧ (∃ x, passes x) ∧ ∀ f ∈ known, ∀ s, ¬passes (f s)

theorem test_not_formula : testNotFormula :=
  ⟨fun x => x = 1, fun x => x = 1, {fun _ => 0}, fun _ h => h, ⟨1, rfl⟩, by
    intro f hf s
    rw [Set.mem_singleton_iff] at hf
    subst hf
    simp⟩

structure Org where
  lifespan : ℝ
  horizon : ℝ

theorem long_lived_short_sighted : ∃ founder bureau : Org,
    founder.lifespan < bureau.lifespan ∧ bureau.horizon < founder.horizon ∧
      20 ≤ founder.horizon :=
  ⟨⟨80, 30⟩, ⟨200, 2⟩, by norm_num, by norm_num, by norm_num⟩

/-- Company value: the founder's multiplier times everyone's work. -/
def companyValue (founder : ℝ) (work : List ℝ) : ℝ := founder * work.sum

theorem multiplier : ∃ (great weak : ℝ) (work : List ℝ), (∀ w ∈ work, 0 < w) ∧
    10 * companyValue weak work < companyValue great work ∧ 0 < companyValue weak work :=
  ⟨10, 0.5, [1, 1], by norm_num, by norm_num [companyValue], by norm_num [companyValue]⟩

/-- Harm as a function of how much one believes the myth (0 = none, 1 = total). -/
noncomputable def harm (m : ℝ) : ℝ := (m - 1/2) ^ 2

theorem two_dangers :
    harm 0 = harm 1 ∧ (∀ m, 0 ≤ m → m ≤ 1 → harm m ≤ harm 1) ∧ harm (1/2) < harm 1 := by
  refine ⟨by norm_num [harm], fun m h0 h1 => ?_, by norm_num [harm]⟩
  unfold harm
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

/-! ## Consistency of the chapter's premises -/

def kenMost : Founder → ℝ
  | .howery => 1
  | _ => 0

def ch14Premises (abroad : Founder → Bool) (normality : Founder → ℝ) (θ : ℝ)
    (w : WealthKind → ℝ) (k : ℝ) (others : List Member) (s : Member)
    (founderOrg bureau : Org) (great weak : ℝ) (work : List ℝ) (value : ℕ → ℕ → Prop) : Prop :=
  count abroad = 4 ∧ (∀ f, escapedCommunism f = true → abroad f = true) ∧
  abroad .simmons = false ∧ abroad .howery = false ∧
  (∀ f, normality f ≤ normality .howery) ∧ normality .howery < θ ∧
  richIn w .paper ∧ ¬richIn w .cash ∧ 0 < k ∧
  others ≠ [] ∧ (∀ m ∈ others, s.resist < m.resist) ∧ (∀ m ∈ others, m.defuse < s.defuse) ∧
  founderOrg.lifespan < bureau.lifespan ∧ bureau.horizon < founderOrg.horizon ∧
  20 ≤ founderOrg.horizon ∧ founderOrg.horizon ≤ 30 ∧
  (∀ x ∈ work, 0 < x) ∧ 10 * companyValue weak work < companyValue great work ∧
  onlyWay club ∧ appleRecord value

theorem ch14_consistent :
    ∃ abroad normality θ w k others s founderOrg bureau great weak work value,
      ch14Premises abroad normality θ w k others s founderOrg bureau great weak work value := by
  refine ⟨fun f => !(f == .simmons || f == .howery), kenMost, 2, cashPoorPaperRich, 1,
    [⟨1, 0⟩], ⟨0, 1⟩, ⟨80, 30⟩, ⟨200, 2⟩, 10, 0.5, [1, 1], fun _ a => a = 1, ?_⟩
  unfold ch14Premises
  refine ⟨by decide, fun f => by cases f <;> decide, rfl, rfl, fun f => by cases f <;> norm_num [kenMost],
    by norm_num [kenMost], by norm_num [richIn, cashPoorPaperRich],
    by norm_num [richIn, cashPoorPaperRich], by norm_num, by simp, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [companyValue],
    by unfold onlyWay; decide, fun h0 => absurd (h0 : (0 : ℕ) = 1) (by decide), rfl⟩

/-! ## The ledger -/

open ZeroToLean in
def ledger : List Claim := [
  -- The Founder's Paradox (opening)
  { id := "ch14.paypal-counts", chapter := .ch 14, section_ := "The Founder's Paradox",
    text := "Of PayPal's six founders, four had built bombs in high school, five were 23 or younger, four were born outside the U.S., and three (Yu Pan, Luke Nosek, Max Levchin) had escaped communist countries.",
    kind := .numeric,
    reading := "Counts checked against a list of the six; the three escapees are named, so that count is checked, and the others must fit inside six.",
    prop := six.length = 6 ∧ six.Nodup ∧ count escapedCommunism = 3 ∧ 3 ≤ 4 ∧ 4 ≤ 6 ∧ 5 ≤ 6,
    verdict := .computed paypal_counts },
  { id := "ch14.fourth-abroad", chapter := .ch 14, section_ := "The Founder's Paradox",
    text := "Four of the six were born outside the United States.",
    kind := .argument,
    reading := "The three escapees are among the four. Simmons grew up in an Illinois trailer park and Howery had a privileged American childhood; both read as U.S.-born (a reader could dispute this for Simmons).",
    prop := ∀ abroad : Founder → Bool, count abroad = 4 →
      (∀ f, escapedCommunism f = true → abroad f = true) →
      abroad .simmons = false → abroad .howery = false → abroad .thiel = true,
    verdict := .proved fourth_abroad_is_thiel,
    note := "The counts force the fourth foreign-born founder to be the narrator himself, which matches his birth in Germany (a fact from outside the book)." },
  { id := "ch14.eccentric-six", chapter := .ch 14, section_ := "The Founder's Paradox",
    text := "The six could have been seen as eccentric: Nosek signed up for cryonics, Levchin was proudly stateless, Simmons escaped a trailer park; only Howery fit the privileged stereotype, and even he took a third of a bank's salary offer to join.",
    kind := .argument,
    reading := "Howery is the most normal of the six; 'even he wasn't entirely normal' means his normality falls below full normality θ. Conclusion: all six fall below θ.",
    prop := ∀ (F : Type) (normality : F → ℝ) (ken : F) (θ : ℝ),
      (∀ f, normality f ≤ normality ken) → normality ken < θ → ∀ f, normality f < θ,
    verdict := .proved fun _ n k θ h1 h2 => most_normal_unusual n k θ h1 h2,
    note := "Valid: if the most normal member is unusual, all are. The text gives no unusual trait for the narrator or for Yu Pan beyond escaping communism; the argument covers them only through the 'most normal' premise." },
  { id := "ch14.remember-exaggerate", chapter := .ch 14, section_ := "The Founder's Paradox",
    text := "Are founders really unusual, or do we only remember and inflate their oddest traits?",
    kind := .empirical,
    reading := "The book raises the selection worry itself and does not settle it here; recorded as an open question.",
    prop := True, verdict := .premise },
  { id := "ch14.powerful-dangerous", chapter := .ch 14, section_ := "The Founder's Paradox",
    text := "A company led by a distinctive individual rather than an interchangeable manager gains power and also takes on more danger.",
    kind := .argument,
    reading := "Powerful: higher expected outcome. Dangerous: higher variance and a worse worst case. Modeled as two-outcome bets; a founder bet and a manager bet are exhibited with both properties.",
    prop := ∃ pf hf lf pm hm lm : ℝ,
      mean2 pm hm lm < mean2 pf hf lf ∧ var2 pm hm lm < var2 pf hf lf ∧ lf < lm,
    verdict := .witnessed powerful_and_dangerous,
    note := "Both can hold at once: a founder can raise the mean and the spread together, so 'more powerful but more dangerous' is not a contradiction." },
  -- The Difference Engine
  { id := "ch14.bell-and-fat-tails", chapter := .ch 14, section_ := "The Difference Engine",
    text := "Most people are in the middle of a bell curve; since many founders seem extreme, one might guess founders' traits have fatter tails.",
    kind := .definition,
    reading := "Five-point scale. Bell: most mass in the middle. Fat tails: more mass at the ends than the bell, but still more in the middle. Inverted: more mass at the ends than in the middle. One distribution of each shape is exhibited.",
    prop := tails bell < middle bell ∧ tails bell < tails fat ∧ tails fat < middle fat ∧
      middle inverted < tails inverted,
    verdict := .witnessed shapes },
  { id := "ch14.opposite-traits", chapter := .ch 14, section_ := "The Difference Engine",
    text := "Opposite traits are normally exclusive (no one is both rich and poor at once), but founders have them together: cash poor yet millionaires on paper, insiders and outsiders, famous and infamous.",
    kind := .argument,
    reading := "Two readings. Same respect: a trait and its negation together, which no one can have. Indexed: each trait has its own respect (cash vs paper wealth), time or observer; a cash-poor, paper-rich founder is exhibited.",
    prop := oppositesClaim,
    verdict := .witnessed opposites,
    note := "In one respect the paradox is a contradiction; in two respects it is consistent, and the book's own example (cash vs paper) supplies the two respects. So the traits are not opposite in the strict sense, and the 'paradox' is rarity, not logic." },
  { id := "ch14.oscillate", chapter := .ch 14, section_ := "The Difference Engine",
    text := "Founders may oscillate between sullen jerkiness and appealing charisma.",
    kind := .argument,
    reading := "Indexed by time: charming at one moment, not at the next. Such a pattern is exhibited.",
    prop := ∃ charming : ℕ → Bool, ∀ t, charming (t + 1) = !charming t,
    verdict := .witnessed oscillates },
  { id := "ch14.fame-infamy", chapter := .ch 14, section_ := "The Difference Engine",
    text := "When founders succeed they attract both fame and infamy.",
    kind := .argument,
    reading := "Indexed by observer: one admires, another condemns. Two observers' opinions are exhibited, one positive and one negative; this shows only that the two can coexist.",
    prop := ∃ opinion : Bool → ℤ, 0 < opinion true ∧ opinion false < 0,
    verdict := .witnessed fame_and_infamy },
  { id := "ch14.inverse-normal", chapter := .ch 14, section_ := "The Difference Engine",
    text := "Plotted out, founders' traits appear to follow an inverse normal distribution.",
    kind := .argument,
    reading := "Literal: the same kind of plot as the two before it, one point per founder. Claim tested: a U-shaped plot of founders shows that founders hold both extremes at once. Charitable: one point per founder per respect.",
    prop := uShapeShowsSimultaneity,
    verdict := .repaired uShapePerRespect uShape_refuted uShape_per_respect,
    flaw := some .nonSequitur, minor := true,
    note := "A U-shaped plot with one point per founder puts each founder at one end, so it cannot show one person at both extremes; plotting each founder once per trait fixes it. 'Inverse normal' is also the name of a different, single-peaked distribution." },
  { id := "ch14.four-sources", chapter := .ch 14, section_ := "The Difference Engine",
    text := "Founders' extreme traits may come from nature, nurture, their own exaggeration or others' exaggeration; all can be present at once, reinforcing each other, so unusual people end up acting and seeming even more unusual.",
    kind := .argument,
    reading := "Reinforcement read as growth at a positive rate k: each round multiplies visible extremeness by 1 + k. That all four effects can be present at once is taken as given.",
    prop := ∀ (e : ℕ → ℝ) (k : ℝ), 0 < k → 0 < e 0 → (∀ n, e (n + 1) = e n * (1 + k)) → StrictMono e,
    verdict := .proved feedback_grows,
    note := "Valid. Because all four can be present in any mix, no single observation of a founder can say which one is at work; the book does not claim to tell." },
  { id := "ch14.branson", chapter := .ch 14, section_ := "The Difference Engine",
    text := "Branson started a business at 16 and Virgin Records at 22, yet his mane and stunts look cultivated, and the media crowned him king of PR, of branding, even the Ice King: natural genius or good PR? Maybe both.",
    kind := .argument,
    reading := "What the public sees = innate + cultivated. 'Hard to tell' read as: the sum does not fix the parts. Two personas with the same public image and different innate parts are exhibited.",
    prop := ∃ p q : Persona, seen p = seen q ∧ p.innate ≠ q.innate ∧ 0 < p.innate ∧ 0 < p.cultivated,
    verdict := .witnessed branson_unidentified,
    note := "Correct: from the public image alone, different mixes of nature and cultivation can look the same, and 'both' is possible." },
  { id := "ch14.parker-arc", chapter := .ch 14, section_ := "The Difference Engine",
    text := "Sean Parker was arrested for hacking at 16, co-founded Napster three years later, was pushed out when it was shut down, became Facebook's founding president in 2004, and stepped down in 2005.",
    kind := .argument,
    reading := "Insider status indexed by year. The years 1996 (arrest) and 1999 (Napster) use his birth year, 1979, which comes from outside the book; the text gives only his age and 'three years later'. The Facebook dates are from the text. A timeline is exhibited on which his status alternates.",
    prop := parkerArc,
    verdict := .witnessed parker_arc,
    note := "His insider/outsider status alternates over time, so it is consistent." },
  { id := "ch14.napster-figures", chapter := .ch 14, section_ := "The Difference Engine",
    text := "Napster reached 10 million users in its first year and was ordered shut down 20 months after opening.",
    kind := .numeric, reading := "Printed figures with nothing in the text to recompute.",
    prop := True, verdict := .premise },
  { id := "ch14.celebrities-founders", chapter := .ch 14, section_ := "The Difference Engine",
    text := "The most famous people are founders too: every celebrity founds and cultivates a personal brand.",
    kind := .definition, reading := "An explicit widening of 'founder' to personal brands; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch14.gaga", chapter := .ch 14, section_ := "The Difference Engine",
    text := "No one is born looking like Lady Gaga, so she must be a self-made myth; but no normal person would do that to herself, so perhaps she really was born that way.",
    kind := .argument,
    reading := "'Born this way' has two senses: the look (manufactured) and the disposition. The second step needs a premise the text leaves out: that her unusualness is inborn. Models are exhibited with and without it.",
    prop := gagaClaim,
    verdict := .witnessed gaga_both,
    note := "Both senses can hold at once. The premises leave the inborn question open (both cases are consistent), so only the book's hedged 'perhaps' follows." },
  -- Where Kings Come From
  { id := "ch14.oedipus", chapter := .ch 14, section_ := "Where Kings Come From",
    text := "Oedipus, abandoned as an infant and raised in a foreign land yet a brilliant king who solved the Sphinx's riddle, is the model insider/outsider.",
    kind := .empirical, reading := "Myth used as illustration; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch14.romulus", chapter := .ch 14, section_ := "Where Kings Come From",
    text := "Romulus killed Remus for crossing the wall of Rome: law-maker and law-breaker, a self-contradictory insider/outsider.",
    kind := .argument,
    reading := "He made one law (the wall) and broke another (against killing). Such a pair is exhibited.",
    prop := romulusClaim,
    verdict := .witnessed romulus_maker_breaker,
    note := "'Self-contradictory' is figurative: making one law and breaking a different one is consistent." },
  { id := "ch14.myths-extremes", chapter := .ch 14, section_ := "Where Kings Come From",
    text := "Whatever such figures were like in life, their myths remember only the extremes.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch14.scapegoat-function", chapter := .ch 14, section_ := "Where Kings Come From",
    text := "Archaic societies would be torn apart by conflict without a way to stop it, so it helped to put all the blame on one person everyone could agree on: a scapegoat.",
    kind := .empirical, reading := "Girard's thesis, recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch14.scapegoat-weak-powerful", chapter := .ch 14, section_ := "Where Kings Come From",
    text := "A scapegoat is necessarily weak, powerless to stop his own victimization, and also the most powerful member of the community, since only he can defuse the conflict.",
    kind := .argument,
    reading := "One measure of power: weakest and most powerful together is impossible, for any community. Two measures: least power to resist, most power to end the conflict; such a scapegoat is exhibited.",
    prop := scapegoatClaim,
    verdict := .witnessed scapegoat_both,
    note := "Contradictory in one sense of power, consistent in two; the text names the two senses, so the reading is fair." },
  { id := "ch14.worshipped-before-execution", chapter := .ch 14, section_ := "Where Kings Come From",
    text := "Scapegoats were often worshipped before execution; the Aztecs treated victims as earthly forms of the gods they were sacrificed to.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch14.king-god-chiasmus", chapter := .ch 14, section_ := "Where Kings Come From",
    text := "Every king was a living god, and every god a murdered king; perhaps every modern king is a scapegoat who has delayed his own execution.",
    kind := .argument,
    reading := "Untensed: king implies living god, god implies murdered king, and no one is both living and murdered at once; this is shown to leave no kings in any model. Tensed: a king is a living god now and is murdered later; a model with a king is exhibited.",
    prop := chiasmusClaim,
    verdict := .witnessed chiasmus,
    note := "Read without time, the two halves leave no kings at all. Read with time, as the next sentence ('delayed his own execution') invites, they are consistent and a king can exist." },
  -- American Royalty
  { id := "ch14.celebrity-royalty", chapter := .ch 14, section_ := "American Royalty",
    text := "We crown performers (Elvis the king of rock, Michael Jackson the king of pop, Britney the pop princess) and then watch them fall: Elvis's decline, Jackson's trials, Britney's public breakdown.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch14.27-club", chapter := .ch 14, section_ := "American Royalty",
    text := "So many musicians died at 27 (Joplin, Hendrix, Morrison, Cobain, Winehouse) that the set is called the 27 Club; perhaps the only way to be a rock god forever is to die early.",
    kind := .argument,
    reading := "'Only way': every immortal star died early. Test: do the five cases settle it? They fit the rule, and a larger population containing them that breaks it is exhibited.",
    prop := clubClaim,
    verdict := .witnessed club_cases,
    note := "The five cases fit the claim, but adding one long-lived immortal star would break it, and the cases cannot rule that out. Since the book says 'perhaps', it offers a guess, not a conclusion, so no flaw is recorded." },
  { id := "ch14.hughes-feats", chapter := .ch 14, section_ := "American Royalty",
    text := "Howard Hughes built Houston's first radio transmitter at 11 and its first motorcycle the next year, made nine successful films by 30, and set world records for airspeed and for flights across the country and around the world.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch14.hughes-mortal-remark", chapter := .ch 14, section_ := "American Royalty",
    text := "Hughes liked to say he was a mere mortal, not a Greek god, which mortals say only when they want to invite the comparison.",
    kind := .argument,
    reading := "Recorded as an assumption: anyone who says it wants the comparison. That Hughes wanted it is an instance of that premise.",
    prop := True, verdict := .premise,
    note := "The sweeping premise about everyone who says it carries all the weight." },
  { id := "ch14.hughes-medal", chapter := .ch 14, section_ := "American Royalty",
    text := "Hughes did not collect his 1939 Congressional Gold Medal; years later President Truman found it in the White House and mailed it to him.",
    kind := .numeric,
    reading := "Checks 'years later'. Truman became president in 1945 (a date from outside the book), after the 1939 award.",
    prop := (1939 : ℕ) < 1945,
    verdict := .computed (by decide) },
  { id := "ch14.hughes-last-years", chapter := .ch 14, section_ := "American Royalty",
    text := "Hughes's decline began with his third and worst crash in 1946; he spent the last 30 years of his life in self-imposed isolation.",
    kind := .numeric,
    reading := "Hughes died in 1976 (a date from outside the book). 'Last 30 years' read as measured from 1946.",
    prop := (1976 : ℕ) - 1946 = 30,
    verdict := .computed (by decide),
    note := "The arithmetic matches if the 30 years start at the crash; his full withdrawal from public life came somewhat later." },
  { id := "ch14.gates-archetype", chapter := .ch 14, section_ := "American Royalty",
    text := "Gates embodied the founder archetype: an awkward, nerdy dropout outsider and the world's wealthiest insider at once.",
    kind := .argument,
    reading := "Insider or outsider relative to a circle. A model is exhibited with Gates inside the establishment and outside the campus.",
    prop := insiderOutsider gatesIn,
    verdict := .witnessed gates_insider_outsider },
  { id := "ch14.windows-share", chapter := .ch 14, section_ := "American Royalty",
    text := "Windows had 90% of the operating-system market in 2000, when Peter Jennings could ask whether Bill Clinton or Bill Gates was more important.",
    kind := .numeric, reading := "Printed figure with nothing in the text to recompute.",
    prop := True, verdict := .premise },
  { id := "ch14.gates-stepdown", chapter := .ch 14, section_ := "American Royalty",
    text := "In June 2000 a court ordered Microsoft broken up; Gates had stepped down as CEO six months earlier.",
    kind := .numeric,
    reading := "Month precision: Gates stepped down on 13 January 2000 (a date from outside the book), month 1; the court order came in June, month 6. 'Six months' read as allowing one month of rounding.",
    prop := (6 : ℕ) - 1 = 5 ∧ 6 - 5 ≤ 1,
    verdict := .computed (by decide),
    note := "The real gap is under five months (13 January to 7 June), so 'six months' is loose but within a month." },
  { id := "ch14.gates-stagnation", chapter := .ch 14, section_ := "American Royalty",
    text := "The antitrust fight deprived Microsoft of its founder's full engagement, and Microsoft entered a period of relative stagnation; Gates is now better known as a philanthropist.",
    kind := .empirical,
    reading := "A causal claim drawn from one case and the order of events; recorded as an assumption.",
    prop := True, verdict := .premise },
  -- The Return of the King
  { id := "ch14.jobs-gates", chapter := .ch 14, section_ := "The Return of the King",
    text := "Jobs and Gates were opposites in some ways (artist vs businessman, closed vs open, products vs running the world), but both were insider/outsiders.",
    kind := .argument,
    reading := "Opposite on three attributes, the same on a fourth. A record of each man along the book's four attributes is exhibited.",
    prop := jobs.artist ≠ gates.artist ∧ jobs.closed ≠ gates.closed ∧
      jobs.productFirst ≠ gates.productFirst ∧ jobs.insiderOutsider = gates.insiderOutsider,
    verdict := .witnessed opposites_alike },
  { id := "ch14.jobs-eccentric", chapter := .ch 14, section_ := "The Return of the King",
    text := "Jobs, a barefoot dropout who refused to shower, could act charismatic or crazy, by mood or by calculation; the eccentricity backfired in 1985, when Apple's board pushed him out.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch14.jobs-dates", chapter := .ch 14, section_ := "The Return of the King",
    text := "Jobs returned 12 years after 1985, as interim CEO in 1997, then introduced the iPod (2001), iPhone (2007) and iPad (2010) before resigning in 2011.",
    kind := .numeric, reading := "Year arithmetic and order.",
    prop := 1985 + 12 = 1997 ∧ 1997 < 2001 ∧ 2001 < 2007 ∧ 2007 < 2010 ∧ 2010 < 2011,
    verdict := .computed (by decide) },
  { id := "ch14.apple-revival", chapter := .ch 14, section_ := "The Return of the King",
    text := "Before Jobs, credentialed executives had taken Apple near bankruptcy and Michael Dell said to shut it down; by 2012 Apple was the most valuable company in the world.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch14.return-shows-no-formula", chapter := .ch 14, section_ := "The Return of the King",
    text := "Jobs's return showed the irreplaceable value of a founder: creating new value cannot be reduced to a formula and applied by professionals.",
    kind := .argument,
    reading := "A formula is a rule, which professionals could follow, that picks an approach for every situation and always creates new value. The Apple record: in Apple's 1997 situation the credentialed professionals' approach created no new value and Jobs's did. As read: the record shows that no formula exists. Charitable: it shows that no rule doing what the professionals did there is a formula, so Jobs was irreplaceable at Apple.",
    prop := appleShowsNoFormula,
    verdict := .repaired jobsIrreplaceableAtApple apple_not_general jobs_irreplaceable,
    flaw := some .hastyGeneralization, minor := true,
    note := "One company's history can illustrate the Preface's 'no formula' thesis but cannot prove it. It does support the narrower claim that Jobs was irreplaceable at Apple." },
  { id := "ch14.formula-vs-seven-questions", chapter := .ch 14, section_ := "The Return of the King",
    text := "Creating new value cannot be reduced to a formula, yet Chapter 13 says that nailing all seven questions means you will succeed.",
    kind := .argument,
    reading := "A formula is a known procedure that outputs a plan; the seven questions are a test on plans. In a toy model, a test is exhibited that guarantees success and that some plan passes, while the one known procedure outputs no passing plan. The model is small: its set of known procedures holds a single constant function, so almost any test would qualify. It shows only that a sufficient test can coexist with no recipe that produces passing plans.",
    prop := testNotFormula,
    verdict := .witnessed test_not_formula,
    note := "In the toy model there is no contradiction: a checklist that recognizes good answers need not be a method for producing them. Whether the book's two statements fit together is taken up in the cross-chapter checks." },
  { id := "ch14.monarchy-bureaucracy", chapter := .ch 14, section_ := "The Return of the King",
    text := "Companies that create new technology resemble feudal monarchies: a founder can decide with authority, inspire loyalty and plan for decades, while bureaucracies outlive any lifetime but act with short horizons.",
    kind := .argument,
    reading := "Lifespan of the organization and planning horizon are different quantities. A founder-led company and a bureaucracy are exhibited with the longer lifespan and the shorter horizon on the same side.",
    prop := ∃ founder bureau : Org, founder.lifespan < bureau.lifespan ∧
      bureau.horizon < founder.horizon ∧ 20 ≤ founder.horizon,
    verdict := .witnessed long_lived_short_sighted,
    note := "The 'paradox' is not a contradiction: living long and planning long are separate things." },
  { id := "ch14.need-founders", chapter := .ch 14, section_ := "The Return of the King",
    text := "The lesson for business: we need founders, and should be more tolerant of founders who seem strange or extreme.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch14.adulation-notoriety", chapter := .ch 14, section_ := "The Return of the King",
    text := "The lesson for founders: prominence and adulation can be swapped for notoriety and demonization at any moment, so be careful.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch14.founder-multiplier", chapter := .ch 14, section_ := "The Return of the King",
    text := "Founders matter not because only their work has value but because a great founder brings out everyone's best work; yet Apple's value depended crucially on one person's vision.",
    kind := .argument,
    reading := "Company value = founder multiplier times the sum of everyone's work. 'Crucially depended' read as: a weaker founder cuts value at least tenfold. Such a case is exhibited.",
    prop := ∃ (great weak : ℝ) (work : List ℝ), (∀ w ∈ work, 0 < w) ∧
      10 * companyValue weak work < companyValue great work ∧ 0 < companyValue weak work,
    verdict := .witnessed multiplier,
    note := "Consistent: in a multiplier model everyone's work has value and the value still depends crucially on the founder." },
  { id := "ch14.no-galts-gulch", chapter := .ch 14, section_ := "The Return of the King",
    text := "We are not called to worship Randian prime movers: Rand's villains were real but her heroes fake; there is no Galt's Gulch and no secession from society.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch14.two-dangers", chapter := .ch 14, section_ := "The Return of the King",
    text := "The greatest danger for a founder is to believe his own myth until he loses his mind; just as insidious for any business is losing all sense of myth.",
    kind := .argument,
    reading := "Harm as a function of belief in the myth, from none (0) to total (1). A harm function is exhibited in which both ends are worst and equally bad and the middle is best.",
    prop := harm 0 = harm 1 ∧ (∀ m, 0 ≤ m → m ≤ 1 → harm m ≤ harm 1) ∧ harm (1/2) < harm 1,
    verdict := .witnessed two_dangers,
    note := "'Single greatest' and 'equally insidious' fit together when the two dangers are the two ends of one scale." },
  { id := "ch14.consistent", chapter := .ch 14, section_ := "The Return of the King",
    text := "The chapter's premises can all hold together.",
    kind := .argument,
    reading := "One model is exhibited: the PayPal counts and backgrounds, Howery as most normal yet unusual, cash-poor and paper-rich wealth, a positive feedback rate, a scapegoat weakest in one power and strongest in another, founder and bureaucracy lifespans and horizons (with the founder's horizon at 20 to 30 years, as the Conclusion requires), the founder multiplier, the 27 Club cases and the Apple record.",
    prop := ∃ abroad normality θ w k others s founderOrg bureau great weak work value,
      ch14Premises abroad normality θ w k others s founderOrg bureau great weak work value,
    verdict := .witnessed ch14_consistent }
]

end ZeroToLean.Ch14
