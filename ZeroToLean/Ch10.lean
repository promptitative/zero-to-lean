import Mathlib
import ZeroToLean.Core

/-!
# Chapter 10: The Mechanics of Mafia

Concepts: culture as the company itself (not its perks), the PayPal Mafia, hiring for fit over
raw talent, the 20th-employee question, mission and team as the only good recruiting answers,
the perk war, "different in the same way", one responsibility per person, and the line from
consultancy to cult.

Main findings:
* "Even in purely financial terms" a transactional job is not always the worse use of time; the
  claim needs the unstated premise that the relationships are worth more than the pay given up.
* "Everyone does exactly one unique thing" is a one-to-one map, so a company needs at least as
  many separate responsibilities as people (pigeonhole).
* "Same outside, distinct inside" and "fluid roles, yet one thing each" look opposed but are
  reconciled by models.
* The cult–consultant line cannot show the difference the book calls the biggest one (being
  right or wrong).
-/

namespace ZeroToLean.Ch10

noncomputable section

/-! ## Culture is the company -/

/-- A company: its people, its mission and the trappings around them (office, perks, policies,
slogans). -/
structure Company (Person Mission Trappings : Type) where
  team : Set Person
  mission : Mission
  trappings : Trappings

/-- "No company has a culture; every company is a culture." Read: culture depends on the team
and the mission and on nothing else. -/
def culture {P M T : Type} (c : Company P M T) : Set P × M := (c.team, c.mission)

/-- Redecorating, new HR policies or new buzzwords change the trappings, not the culture. -/
theorem trappings_dont_change_culture {P M T : Type} (c : Company P M T) (t : T) :
    culture { c with trappings := t } = culture c := rfl

/-- Whoever picks the team picks the culture. -/
theorem recruiter_sets_culture {P M T : Type} (c : Company P M T) (hires : Set P) :
    (culture { c with team := hires }).1 = hires := rfl

/-- Perks multiply what substance there is. -/
def cultureValue (substance perks : ℝ) : ℝ := substance * (1 + perks)

theorem perks_need_substance (p : ℝ) : cultureValue 0 p = 0 := by simp [cultureValue]

/-! ## Beyond professionalism -/

/-- The companies the chapter lists as founded or co-founded by PayPal alumni after the sale. -/
def mafiaCompanies : List String :=
  ["SpaceX", "Tesla Motors", "LinkedIn", "YouTube", "Yelp", "Yammer", "Palantir"]

theorem seven_companies : mafiaCompanies.length = 7 := rfl

/-- A firm as the chapter describes it. -/
structure Firm where
  talented : Bool
  fit : Bool
  strongTies : Bool

/-- The New York law firm: impressive individuals, not hired for fit, thin relationships. -/
def lawFirm : Firm := ⟨true, false, false⟩

/-- Early PayPal: talented people hired for wanting to work with each other. -/
def paypal : Firm := ⟨true, true, true⟩

theorem cases_talent_vs_fit :
    (¬∀ f ∈ [lawFirm, paypal], f.talented = true → f.strongTies = true) ∧
    (∀ f ∈ [lawFirm, paypal], f.strongTies = f.fit) := by
  constructor
  · intro h
    have := h lawFirm (by simp) rfl
    simp [lawFirm] at this
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> rfl

/-- Money value of time spent in a job: the pay, plus the money value of the lasting
relationships it leaves behind. -/
def jobReturn (pay ties : ℝ) : ℝ := pay + ties

/-- As stated: a job that leaves no lasting relationships is always the worse use of time, even
in purely financial terms. -/
def transactionalAlwaysWorse : Prop :=
  ∀ payT payK ties : ℝ, 0 < ties → jobReturn payT 0 < jobReturn payK ties

theorem transactional_refuted : ¬transactionalAlwaysWorse := by
  intro h
  have := h 3 1 1 one_pos
  norm_num [jobReturn] at this

/-- Repaired: the tight-knit job wins whenever its relationships are worth more than the extra
pay of the transactional one. -/
def tiesWinIfWorthMoreThanPayGap : Prop :=
  ∀ payT payK ties : ℝ, payT - payK < ties → jobReturn payT 0 < jobReturn payK ties

theorem ties_repaired : tiesWinIfWorthMoreThanPayGap := by
  intro a b c h
  unfold jobReturn
  linarith

/-! ## Recruiting -/

/-- What a recruit weighs, in common units. -/
structure Offer where
  money : ℝ
  prestige : ℝ
  mission : ℝ
  team : ℝ

def appeal (o : Offer) : ℝ := o.money + o.prestige + o.mission + o.team

/-- If Google leads on money and prestige and the recruit still picks the startup, the startup's
mission and team must beat Google's. -/
theorem twentieth_engineer (s g : Offer) (hm : s.money ≤ g.money) (hp : s.prestige ≤ g.prestige)
    (hwin : appeal g < appeal s) : g.mission + g.team < s.mission + s.team := by
  unfold appeal at hwin
  linarith

/-- A claim every company makes adds the same amount to every option and cannot change the
ranking. -/
theorem common_claim_cancels {ι : Type} (u : ι → ℝ) (k : ℝ) (a b : ι) :
    u a + k < u b + k ↔ u a < u b := add_lt_add_iff_right k

/-- The value you add: the outcome with you minus the outcome without you. -/
def counterfactual (withYou withoutYou : ℝ) : ℝ := withYou - withoutYou

/-- If your contribution is positive, something happens only because of you. -/
theorem unique_needs_gap (w w' : ℝ) (h : 0 < counterfactual w w') : w ≠ w' := by
  unfold counterfactual at h
  intro e
  rw [e, sub_self] at h
  exact lt_irrefl 0 h

/-- A recruit judges the mission and the team. -/
structure Recruit where
  likesMission : Bool
  likesTeam : Bool

def joins (r : Recruit) : Bool := r.likesMission && r.likesTeam

theorem mission_not_enough : ¬∀ r : Recruit, r.likesMission = true → joins r = true := by
  intro h
  have := h ⟨true, false⟩ rfl
  simp [joins] at this

/-- A recruit with weights `wm` (mission) and `wp` (perks) picks the startup when its mission
lead `mg` outweighs Google's perk lead `pg`. -/
def prefersStartup (wm wp mg pg : ℝ) : Prop := wp * pg ≤ wm * mg

/-- A recruit who does not pick you now, and could be won only with more perks, puts less weight
on mission relative to perks than any recruit who already picks you. -/
theorem perk_hire_cares_less (wm1 wp1 wm2 wp2 mg pg : ℝ) (hmg : 0 < mg) (hwp1 : 0 < wp1)
    (hwp2 : 0 < wp2) (r1 : prefersStartup wm1 wp1 mg pg) (r2 : ¬prefersStartup wm2 wp2 mg pg) :
    wm2 * wp1 < wm1 * wp2 := by
  unfold prefersStartup at r1 r2
  rw [not_le] at r2
  have h1 : wm2 * mg * wp1 < wp2 * pg * wp1 := mul_lt_mul_of_pos_right r2 hwp1
  have h2 : wp1 * pg * wp2 ≤ wm1 * mg * wp2 := mul_le_mul_of_nonneg_right r1 (le_of_lt hwp2)
  have h3 : wm2 * wp1 * mg < wm1 * wp2 * mg := by linarith
  exact lt_of_mul_lt_mul_right h3 (le_of_lt hmg)

/-! ## Same outside, distinct inside -/

/-- Each employee has an outlook (what is shared) and a role (what is done). -/
structure Staff (E Outlook Role : Type) where
  outlook : E → Outlook
  role : E → Role

/-- "Different in the same way": everyone shares one outlook, and it is not the outsiders'. -/
def differentSameWay {E O R : Type} (s : Staff E O R) (outsiders : O) : Prop :=
  ∃ o, o ≠ outsiders ∧ ∀ e, s.outlook e = o

/-- "Sharply distinguished by work": no two employees share a role. -/
def distinguishedByWork {E O R : Type} (s : Staff E O R) : Prop := Function.Injective s.role

def hoodieStaff : Staff (Fin 3) Bool (Fin 3) := ⟨fun _ => true, id⟩

theorem same_outside_distinct_inside :
    differentSameWay hoodieStaff false ∧ distinguishedByWork hoodieStaff :=
  ⟨⟨true, by decide, fun _ => rfl⟩, Function.injective_id⟩

/-- A hire: a view of the world and a place of origin. -/
structure Hire where
  worldview : Bool
  origin : ℕ

theorem similar_in_worldview_only :
    ∃ team : Fin 3 → Hire, (∀ i j, (team i).worldview = (team j).worldview) ∧
      ∃ i j, (team i).origin ≠ (team j).origin :=
  ⟨fun i => ⟨true, i.val⟩, fun _ _ => rfl, ⟨0, 1, by decide⟩⟩

/-- Time a small team loses to coordination: a base cost plus `k` per pair of people who see the
world differently. -/
def coordinationCost (base k : ℝ) (disagreeingPairs : ℕ) : ℝ := base + k * disagreeingPairs

theorem shared_view_cheapest (base k : ℝ) (hk : 0 ≤ k) (n : ℕ) :
    coordinationCost base k 0 ≤ coordinationCost base k n := by
  unfold coordinationCost
  have h : (0 : ℝ) ≤ k * (n : ℝ) := mul_nonneg hk (Nat.cast_nonneg n)
  simp only [Nat.cast_zero, mul_zero, add_zero]
  linarith

/-! ## Do one thing -/

/-- Two possible assignments of work, scored on talent fit and on conflict between colleagues. -/
def talentScore (a : Bool) : ℝ := if a then 10 else 9

def conflictCost (a : Bool) : ℝ := if a then 5 else 0

theorem talent_optimum_not_overall :
    talentScore false < talentScore true ∧
      talentScore true - conflictCost true < talentScore false - conflictCost false := by
  norm_num [talentScore, conflictCost]

/-- Pigeonhole: one unique responsibility per person needs at least as many responsibilities as
people. -/
theorem one_thing_pigeonhole : ∀ (E T : Type) [Fintype E] [Fintype T] (r : E → T),
    Function.Injective r → Fintype.card E ≤ Fintype.card T := by
  intro E T _ _ r h
  exact Fintype.card_le_of_injective r h

/-- Two different people holding the same responsibility. -/
def sameJobFight {E T : Type} (r : E → T) : Prop := ∃ a b, a ≠ b ∧ r a = r b

theorem one_thing_no_fights {E T : Type} (r : E → T) (h : Function.Injective r) :
    ¬sameJobFight r := by
  rintro ⟨a, b, hne, heq⟩
  exact hne (h heq)

/-- If every fight in question is a turf fight (two different people, one responsibility),
a one-to-one assignment leaves none. -/
theorem unique_roles_no_turf_fights {E T : Type} (r : E → T) (fight : E → E → Prop)
    (hturf : ∀ a b, fight a b → a ≠ b ∧ r a = r b) (h : Function.Injective r) :
    ∀ a b, ¬fight a b :=
  fun a b hf => (hturf a b hf).1 (h (hturf a b hf).2)

/-- Roles change from one month to the next while, each month, everyone has exactly one thing
of their own. -/
theorem fluid_but_unique :
    ∃ r : ℕ → Bool → Bool, (∀ t, Function.Injective (r t)) ∧ r 0 ≠ r 1 := by
  refine ⟨fun t => if t = 0 then id else not, ?_, ?_⟩
  · intro t a b h
    by_cases ht : t = 0 <;> simp_all
  · intro h
    have := congrFun h true
    simp at this

/-! ## Cults and consultants -/

/-- A culture on the book's line: `dedication` runs from 0 (a consultancy: no mission of its own,
people passing through) to 1 (a cult: members live only for the group). `right` records whether
the group's central belief is true, which the line does not show. -/
structure Culture where
  dedication : ℝ
  right : Bool

def isCult (c : Culture) : Prop := c.dedication = 1

def isConsultancy (c : Culture) : Prop := c.dedication = 0

theorem poles_distinct (c : Culture) : ¬(isCult c ∧ isConsultancy c) := by
  rintro ⟨h1, h0⟩
  unfold isCult at h1
  unfold isConsultancy at h0
  rw [h1] at h0
  exact one_ne_zero h0

/-- The line cannot separate a startup that is right from a cult that is wrong. -/
theorem line_misses_rightness :
    ∃ c₁ c₂ : Culture, c₁.dedication = c₂.dedication ∧ c₁.right ≠ c₂.right :=
  ⟨⟨9 / 10, true⟩, ⟨9 / 10, false⟩, rfl, by decide⟩

theorem startup_near_cult : ∃ d : ℝ, 1 / 2 < d ∧ d < 1 := ⟨9 / 10, by norm_num, by norm_num⟩

/-- Chance the group is right after outsiders find it baffling, by Bayes' rule. -/
def posteriorRight (prior likeR likeW : ℝ) : ℝ :=
  prior * likeR / (prior * likeR + (1 - prior) * likeW)

/-- If outsiders are baffled by right and wrong fanatics alike, being baffling changes nothing. -/
theorem baffled_uninformative (prior l : ℝ) (hl : 0 < l) : posteriorRight prior l l = prior := by
  unfold posteriorRight
  rw [show prior * l + (1 - prior) * l = l by ring, mul_div_assoc, div_self hl.ne', mul_one]

/-! ## One model for the whole chapter -/

def ch10Model : Prop :=
  ∃ (s : Staff (Fin 3) Bool (Fin 3)) (startup google : Offer) (d prior l : ℝ),
    differentSameWay s false ∧ distinguishedByWork s ∧ ¬sameJobFight s.role ∧
    startup.money ≤ google.money ∧ startup.prestige ≤ google.prestige ∧
    appeal google < appeal startup ∧
    1 / 2 < d ∧ d < 1 ∧ 0 < l ∧ posteriorRight prior l l = prior ∧
    (∀ f ∈ [lawFirm, paypal], f.strongTies = f.fit) ∧ cultureValue 0 1 = 0

theorem ch10_consistent : ch10Model :=
  ⟨hoodieStaff, ⟨1, 1, 5, 5⟩, ⟨2, 2, 1, 1⟩, 9 / 10, 1 / 2, 1,
    same_outside_distinct_inside.1, same_outside_distinct_inside.2,
    one_thing_no_fights _ same_outside_distinct_inside.2,
    by norm_num, by norm_num, by norm_num [appeal], by norm_num, by norm_num, one_pos,
    baffled_uninformative _ _ one_pos, cases_talent_vs_fit.2, perks_need_substance 1⟩

/-! ## The ledger -/

open ZeroToLean in
def ledger : List Claim := [
  { id := "ch10.perks-without-substance", chapter := .ch 10, section_ := "The Mechanics of Mafia",
    text := "The Silicon Valley picture of an ideal culture (beanbags, sushi chefs, pets at work) has perks but no substance, and perks without substance do not work.",
    kind := .argument,
    reading := "Recorded as an assumption. Read as culture value = substance × (1 + perks): perks scale whatever substance there is, so with zero substance any level of perks gives zero (theorem perks_need_substance). That model restates the claim rather than testing it.",
    prop := True, verdict := .premise,
    note := "Under an additive reading (perks add value on their own) it would fail; the book gives no evidence for choosing one over the other." },
  { id := "ch10.company-is-a-culture", chapter := .ch 10, section_ := "The Mechanics of Mafia",
    text := "Culture does not exist apart from the company: no company has a culture, every company is one. Decorators, HR consultants and branding specialists cannot supply it.",
    kind := .definition,
    reading := "Recorded as the definition used in this chapter: a company is a team, a mission and trappings (office, perks, policies, slogans), and culture is a function of team and mission only. Changing the trappings then leaves it as it was by construction (theorem trappings_dont_change_culture).",
    prop := True, verdict := .premise },
  { id := "ch10.startup-is-team-on-mission", chapter := .ch 10, section_ := "The Mechanics of Mafia",
    text := "A startup is a team of people on a mission, and a good culture is what that looks like from the inside.",
    kind := .definition,
    reading := "Recorded as the definition used in this chapter: the culture of a company is the pair (team, mission).",
    prop := True, verdict := .premise },
  { id := "ch10.paypal-mafia", chapter := .ch 10, section_ := "Beyond Professionalism",
    text := "PayPal sold to eBay for $1.5 billion in 2002; so many alumni went on to help each other start and fund tech companies that they became known as the PayPal Mafia.",
    kind := .empirical, reading := "Historical record; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch10.seven-billion-dollar-companies", chapter := .ch 10, section_ := "Beyond Professionalism",
    text := "Since the sale, alumni founded or co-founded SpaceX, Tesla Motors, LinkedIn, YouTube, Yelp, Yammer and Palantir, and all seven are worth more than $1 billion each.",
    kind := .numeric,
    reading := "Checks the count only: the companies named number seven. The valuations are taken as reported.",
    prop := mafiaCompanies.length = 7,
    verdict := .computed seven_companies },
  { id := "ch10.culture-transcends", chapter := .ch 10, section_ := "Beyond Professionalism",
    text := "PayPal's office amenities never got press, but the team did very well together and individually, which shows the culture was strong enough to outlast the company.",
    kind := .empirical,
    reading := "'Together' is read as evidence that the ties outlasted PayPal (alumni kept founding and investing with each other). Recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "The joint ventures are direct evidence of lasting ties. The individual successes say less about culture: the same people were also talented and had money from the sale." },
  { id := "ch10.talent-is-not-enough", chapter := .ch 10, section_ := "Beyond Professionalism",
    text := "PayPal did not build its team by picking the most talented résumés; at a New York law firm Thiel had seen impressive individuals with oddly thin relationships.",
    kind := .argument,
    reading := "The book's two cases, encoded. Law firm: talented, not hired for fit, thin ties. PayPal: talented, hired for fit, strong ties. In this model the law firm refutes 'talent alone gives strong ties', and both cases fit 'strong ties go with fit'.",
    prop := (¬∀ f ∈ [lawFirm, paypal], f.talented = true → f.strongTies = true) ∧
      (∀ f ∈ [lawFirm, paypal], f.strongTies = f.fit),
    verdict := .witnessed cases_talent_vs_fit,
    note := "One counterexample is enough to refute 'talent is enough'. That fit causes strong ties rests on two cases, which can illustrate the idea but not test it." },
  { id := "ch10.professionalism-irrational", chapter := .ch 10, section_ := "Beyond Professionalism",
    text := "A merely professional, transactional view of work is not even rational: if your time at work leaves no lasting relationships, you invested it badly, even in purely financial terms.",
    kind := .argument,
    reading := "A job's financial return is its pay plus the money value of the relationships it leaves. As stated: any job that leaves no relationships returns less than any job that leaves some.",
    prop := transactionalAlwaysWorse,
    verdict := .repaired tiesWinIfWorthMoreThanPayGap transactional_refuted ties_repaired,
    flaw := some .nonSequitur,
    note := "A transactional job paying 3 beats a tight-knit one paying 1 whose ties are worth 1. The claim needs a premise the book does not state: the relationships must be worth more than the pay given up to get them." },
  { id := "ch10.hire-for-fit", chapter := .ch 10, section_ := "Beyond Professionalism",
    text := "PayPal hired talented people who would enjoy working together and were excited to work with this team in particular, expecting stronger ties to make them happier, better at work and more successful later.",
    kind := .normative, reading := "A hiring policy and its expected payoff; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch10.recruiting-core", chapter := .ch 10, section_ := "Recruiting Conspirators",
    text := "Recruiting is a core competency and should never be outsourced, because you need people who will work together well after they are hired.",
    kind := .argument,
    reading := "Recorded as an assumption. With culture a function of team and mission (ch10.company-is-a-culture), whoever picks the team picks the culture by construction (theorem recruiter_sets_culture), so outsourcing recruiting hands that choice to someone else.",
    prop := True, verdict := .premise,
    note := "It shows what outsourcing hands over; 'never' goes further than the argument does." },
  { id := "ch10.first-five", chapter := .ch 10, section_ := "Recruiting Conspirators",
    text := "The first four or five employees may join for large equity stakes or high-profile responsibilities.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch10.twentieth-engineer", chapter := .ch 10, section_ := "Recruiting Conspirators",
    text := "The question that matters: why would someone join as your 20th engineer when Google offers more money and more prestige?",
    kind := .argument,
    reading := "A recruit adds money, prestige, mission and team in common units and picks the higher total. If Google leads on money and prestige and she still picks you, your mission plus team must beat Google's.",
    prop := ∀ s g : Offer, s.money ≤ g.money → s.prestige ≤ g.prestige → appeal g < appeal s →
      g.mission + g.team < s.mission + s.team,
    verdict := .proved fun s g hm hp hw => twentieth_engineer s g hm hp hw,
    note := "Valid under the additive model. This is why the chapter turns to mission and team: they are the only terms left where a small company can lead." },
  { id := "ch10.bad-answers", chapter := .ch 10, section_ := "Recruiting Conspirators",
    text := "Pitches about more valuable options, the smartest colleagues or the hardest problems are bad answers, because every company makes them.",
    kind := .argument,
    reading := "A claim every company makes adds the same amount k to every option, so it cannot change which option ranks higher.",
    prop := ∀ (ι : Type) (u : ι → ℝ) (k : ℝ) (a b : ι), (u a + k < u b + k ↔ u a < u b),
    verdict := .proved fun _ u k a b => common_claim_cancels u k a b,
    note := "Valid. The same test applies to the book's own pitch ('irreplaceable work on a unique problem alongside great people'): it helps only if the specifics behind it differ from company to company, which is why the book says good answers are company-specific." },
  { id := "ch10.mission-unique", chapter := .ch 10, section_ := "Recruiting Conspirators",
    text := "A compelling mission is not about importance in general but about doing something important that no one else will get done; only that makes its importance unique.",
    kind := .argument,
    reading := "Your contribution is the outcome with you minus the outcome without you. If it is positive, the two outcomes differ, so something happens only because of you. Outcomes include when and how well a thing is done.",
    prop := ∀ w w' : ℝ, 0 < counterfactual w w' → w ≠ w',
    verdict := .proved unique_needs_gap,
    note := "Holds when 'get done' covers timing and quality. On the narrow reading (whether it ever gets done at all), 'only' fails: doing something years before anyone else would also make your work count." },
  { id := "ch10.paypal-mission", chapter := .ch 10, section_ := "Recruiting Conspirators",
    text := "At PayPal, recruits excited by a new digital currency to replace the U.S. dollar were a fit; those who were not, were not.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch10.mission-not-enough", chapter := .ch 10, section_ := "Recruiting Conspirators",
    text := "Even a great mission is not enough: the best recruits also ask whether these are people they want to work with, and if you cannot show you are a unique match, they probably are not the right ones.",
    kind := .argument,
    reading := "A recruit joins only if she likes both the mission and the team. A model: one who likes the mission but not the team does not join, so liking the mission alone does not settle it.",
    prop := ¬∀ r : Recruit, r.likesMission = true → joins r = true,
    verdict := .witnessed mission_not_enough },
  { id := "ch10.no-perk-war", chapter := .ch 10, section_ := "Recruiting Conspirators",
    text := "Do not fight the perk war: anyone swayed more by free laundry pickup or pet day care would be a bad addition to the team.",
    kind := .argument,
    reading := "Each recruit weighs your mission lead mg against Google's perk lead pg with her own weights (wm, wp). Someone who does not choose you now, and could be won only with more perks, puts less weight on mission relative to perks than anyone who already chooses you.",
    prop := ∀ wm1 wp1 wm2 wp2 mg pg : ℝ, 0 < mg → 0 < wp1 → 0 < wp2 →
      prefersStartup wm1 wp1 mg pg → ¬prefersStartup wm2 wp2 mg pg → wm2 * wp1 < wm1 * wp2,
    verdict := .proved perk_hire_cares_less,
    note := "Valid: extra perks win exactly the recruits who care least about the mission, compared with those you already attract. Whether they are bad additions rests on the book's premise that commitment to the mission is what counts." },
  { id := "ch10.google-of-1999", chapter := .ch 10, section_ := "Recruiting Conspirators",
    text := "Cover basics such as health insurance, then offer what no one else can: irreplaceable work on a unique problem with great people. You cannot be the Google of 2014 on pay or perks, but you can be the Google of 1999.",
    kind := .normative, reading := "Recorded as advice.",
    prop := True, verdict := .premise },
  { id := "ch10.different-same-way", chapter := .ch 10, section_ := "What's Under Silicon Valley's Hoodies",
    text := "From the outside, everyone in your company should be different in the same way; on the inside, each person should be sharply distinguished by her work.",
    kind := .framework,
    reading := "Each employee has an outlook and a role. Outside: everyone shares one outlook, unlike outsiders'. Inside: no two people share a role. The two rules look opposed but concern different attributes.",
    prop := differentSameWay hoodieStaff false ∧ distinguishedByWork hoodieStaff,
    verdict := .witnessed same_outside_distinct_inside,
    note := "Reconciled: a staff of three with one shared outlook and three different roles satisfies both rules. No contradiction." },
  { id := "ch10.branded-tshirts", chapter := .ch 10, section_ := "What's Under Silicon Valley's Hoodies",
    text := "East Coast workers dress alike by industry (skinny jeans or pinstripes); Valley startup workers wear T-shirts and hoodies with their own company's logo, which marks them as a tribe devoted to its mission.",
    kind := .empirical,
    reading := "Both are uniforms; the contrast is that the startup uniform marks the company, not the industry. Recorded as an observation.",
    prop := True, verdict := .premise },
  { id := "ch10.levchin-similar", chapter := .ch 10, section_ := "What's Under Silicon Valley's Hoodies",
    text := "Max Levchin holds that early staff should be as personally similar as possible: small teams with few resources must move fast, and that is easier when everyone shares an understanding of the world.",
    kind := .argument,
    reading := "Coordination cost is a base plus k ≥ 0 for each pair of people who see the world differently. A team with one shared view has no such pairs and so the lowest cost.",
    prop := ∀ (base k : ℝ), 0 ≤ k → ∀ n : ℕ, coordinationCost base k 0 ≤ coordinationCost base k n,
    verdict := .proved shared_view_cheapest,
    note := "Valid under the cost model. The model counts only coordination; it leaves out the cost of a whole team sharing the same blind spots." },
  { id := "ch10.similar-in-worldview", chapter := .ch 10, section_ := "What's Under Silicon Valley's Hoodies",
    text := "The early PayPal team was all the same kind of nerd, yet it did not matter what people looked like or which country they came from.",
    kind := .argument,
    reading := "'As similar as possible' and 'looks and origin did not matter' would clash if similarity covered everything. Similarity is read as a shared worldview only.",
    prop := ∃ team : Fin 3 → Hire, (∀ i j, (team i).worldview = (team j).worldview) ∧
      ∃ i j, (team i).origin ≠ (team j).origin,
    verdict := .witnessed similar_in_worldview_only,
    note := "Reconciled: a team with one worldview and different origins satisfies both statements." },
  { id := "ch10.same-kind-of-nerd", chapter := .ch 10, section_ := "What's Under Silicon Valley's Hoodies",
    text := "The early team loved science fiction, treated Cryptonomicon as required reading, preferred capitalist Star Wars to communist Star Trek, and above all wanted a digital currency controlled by individuals rather than governments; every new hire had to be equally obsessed.",
    kind := .empirical, reading := "A description and a hiring rule; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch10.optimization-breaks-down", chapter := .ch 10, section_ := "Do One Thing",
    text := "Treating job assignment as matching talents to tasks breaks down: roles must change quickly, and assignments are also about relationships between employees.",
    kind := .argument,
    reading := "A model with two possible assignments, scored on talent fit and on conflict between colleagues (the scores are illustrative, not the book's). The best by talent alone (10 against 9) is not the best once conflict (5 against 0) is counted.",
    prop := talentScore false < talentScore true ∧
      talentScore true - conflictCost true < talentScore false - conflictCost false,
    verdict := .witnessed talent_optimum_not_overall,
    note := "Shows the case can arise, not how often: an objective that leaves out relationships can pick the wrong assignment." },
  { id := "ch10.roles-fluid-yet-one-thing", chapter := .ch 10, section_ := "Do One Thing",
    text := "Startup roles cannot stay fixed for long, yet every person should be responsible for exactly one thing.",
    kind := .argument,
    reading := "Assignments are indexed by time. At each time the assignment is one-to-one; it may change from one time to the next.",
    prop := ∃ r : ℕ → Bool → Bool, (∀ t, Function.Injective (r t)) ∧ r 0 ≠ r 1,
    verdict := .witnessed fluid_but_unique,
    note := "Reconciled: two people swap their single responsibilities from one month to the next, and both rules hold every month." },
  { id := "ch10.one-thing-each", chapter := .ch 10, section_ := "Do One Thing",
    text := "Thiel's best move as a manager at PayPal: make every person responsible for just one thing, each person's thing unique, and judge each only on it.",
    kind := .framework,
    reading := "The rule is a one-to-one map from employees to responsibilities. By the pigeonhole principle, the company needs at least as many separate responsibilities as people.",
    prop := ∀ (E T : Type) [Fintype E] [Fintype T] (r : E → T),
      Function.Injective r → Fintype.card E ≤ Fintype.card T,
    verdict := .proved one_thing_pigeonhole,
    note := "A real constraint the book does not mention: as headcount grows, management must keep defining new, separate responsibilities at the same rate." },
  { id := "ch10.roles-reduce-conflict", chapter := .ch 10, section_ := "Do One Thing",
    text := "Defining roles reduced conflict, because most fights inside a company happen when colleagues compete for the same responsibilities; that peace lets long-term relationships form.",
    kind := .argument,
    reading := "The fights in question are turf fights: each is between two different people holding the same responsibility. With each person's one responsibility unique (a one-to-one assignment), there are none.",
    prop := ∀ (E T : Type) (r : E → T) (fight : E → E → Prop),
      (∀ a b, fight a b → a ≠ b ∧ r a = r b) → Function.Injective r → ∀ a b, ¬fight a b,
    verdict := .proved fun _ _ r fight hturf h => unique_roles_no_turf_fights r fight hturf h,
    note := "Valid. It removes only turf fights; the book says 'most' fights are of this kind, so it claims less than peace in general." },
  { id := "ch10.internal-peace", chapter := .ch 10, section_ := "Do One Thing",
    text := "Internal peace is what lets a startup survive at all; factional strife is like an autoimmune disease, where the visible cause of death hides the real one.",
    kind := .empirical, reading := "Read as: survival requires internal peace. Recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "Testable in principle: a startup torn by strife that survives would count against it. The analogy illustrates the claim but is not evidence for it." },
  { id := "ch10.cult-and-consultancy", chapter := .ch 10, section_ := "Of Cults and Consultants",
    text := "At one extreme are cults, whose members spend time only with each other and give up the outside world for belonging and secret truths; at the other are consultancies like Accenture, with no distinctive mission and people passing through without long-term ties.",
    kind := .definition,
    reading := "Dedication on a scale from 0 (consultancy) to 1 (cult). The two poles exclude each other.",
    prop := ∀ c : Culture, ¬(isCult c ∧ isConsultancy c),
    verdict := .proved poles_distinct },
  { id := "ch10.notorious-cults", chapter := .ch 10, section_ := "Of Cults and Consultants",
    text := "Cultures of total dedication look crazy partly because the most notorious cults, such as those of Jim Jones and Charles Manson, were homicidal.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "The book is pointing at a selection effect: judging dedication by the most notorious cases overstates its dangers." },
  { id := "ch10.lukewarm-not-sane", chapter := .ch 10, section_ := "Of Cults and Consultants",
    text := "Entrepreneurs should take extreme dedication seriously; a lukewarm or merely professional attitude is not the only sane one.",
    kind := .normative, reading := "The rhetorical questions are read as assertions; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch10.linear-spectrum", chapter := .ch 10, section_ := "Of Cults and Consultants",
    text := "Every company culture can be plotted on a single line running from consultancy to cult.",
    kind := .framework,
    reading := "A culture's place on the line is its dedication. The book then names the biggest difference between top startups and cults as being right or wrong, which is not a place on the line. Check: two cultures can sit at the same point and differ on it.",
    prop := ∃ c₁ c₂ : Culture, c₁.dedication = c₂.dedication ∧ c₁.right ≠ c₂.right,
    verdict := .witnessed line_misses_rightness,
    note := "Any set of cultures can be put on a line, so the framework cannot fail. But the line leaves out what the book says matters most: a right startup and a wrong cult can sit at the same point." },
  { id := "ch10.startups-near-cult", chapter := .ch 10, section_ := "Of Cults and Consultants",
    text := "The best startups might be seen as slightly less extreme kinds of cults.",
    kind := .framework,
    reading := "Their place on the 0-to-1 line is below 1 but closer to the cult end than to the consultancy end. Only coherence is checked: such a place exists (0.9, say); where real startups sit is not.",
    prop := ∃ d : ℝ, 1 / 2 < d ∧ d < 1,
    verdict := .witnessed startup_near_cult },
  { id := "ch10.right-not-wrong", chapter := .ch 10, section_ := "Of Cults and Consultants",
    text := "Cults tend to be fanatically wrong about something important, while successful startups are fanatically right about something outsiders missed; so do not worry if your company makes no sense to conventional professionals.",
    kind := .argument,
    reading := "Outsiders are baffled by right and wrong fanatics alike, with the same likelihood l. By Bayes' rule, being baffling then leaves your chance of being right where it was.",
    prop := ∀ prior l : ℝ, 0 < l → posteriorRight prior l l = prior,
    verdict := .proved baffled_uninformative,
    note := "Valid in a narrow sense: outsiders' confusion is not evidence that you are wrong. It is no evidence that you are right either. The comparison sets all cults against successful startups only, a sample of survivors, so it gives a founder no test to apply in advance." },
  { id := "ch10.no-secrets-from-consultants", chapter := .ch 10, section_ := "Of Cults and Consultants",
    text := "You will not learn from consultants the secrets a successful startup is right about.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch10.better-a-cult", chapter := .ch 10, section_ := "Of Cults and Consultants",
    text := "It is better to be called a cult, or even a mafia.",
    kind := .normative, reading := "Recorded as advice.",
    prop := True, verdict := .premise,
    note := "The advice pays off only if you are right; the cult end of the line is also where being wrong costs most." },
  { id := "ch10.consistent", chapter := .ch 10, section_ := "The Mechanics of Mafia",
    text := "The premises the chapter's arguments use hold together in one model.",
    kind := .framework,
    reading := "One model: a staff of three with one shared outlook and three separate roles (so no same-job fights); a startup offer that loses to Google on money and prestige but wins overall; a top startup at dedication 0.9; outsiders equally baffled by right and wrong groups; the law-firm and PayPal cases; perks that scale substance.",
    prop := ch10Model,
    verdict := .witnessed ch10_consistent }
]

end

end ZeroToLean.Ch10
