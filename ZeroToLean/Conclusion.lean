import Mathlib
import ZeroToLean.Core

/-!
# Conclusion: Stagnation or Singularity?

Concepts: Bostrom's four patterns for humanity's future (recurrent collapse, plateau,
extinction, takeoff), the book's argument that leaves a choice between "nothing" and
"something", the definition of the Singularity, Kurzweil's trend extrapolation, and the
closing call to make the future better.

Futures are modeled as trajectories: humanity's level of development in each period.
The checks that matter most: whether the four patterns cover every trajectory, whether the
eliminations are sound, and whether "the two most likely scenarios" follows.
-/

namespace ZeroToLean.Conclusion

/-! ## The four patterns -/

inductive Pattern
  | recurrentCollapse | plateau | extinction | takeoff
  deriving DecidableEq, Repr

def allPatterns : List Pattern := [.recurrentCollapse, .plateau, .extinction, .takeoff]

theorem four_patterns :
    allPatterns.length = 4 ∧ allPatterns.Nodup ∧ ∀ p : Pattern, p ∈ allPatterns := by
  refine ⟨rfl, by decide, fun p => ?_⟩
  cases p <;> simp [allPatterns]

/-- Humanity's level of development in each period. -/
abbrev Trajectory := ℕ → ℝ

/-- Extinction: from some period on, nothing. -/
def extinct (x : Trajectory) : Prop := ∃ N, ∀ n ≥ N, x n = 0

/-- Recurrent collapse: declines keep coming back, however far out you look. -/
def recurrentCollapse (x : Trajectory) : Prop := ∀ N, ∃ n ≥ N, x (n + 1) < x n

/-- Plateau: development settles toward a level. -/
def plateau (x : Trajectory) : Prop := ∃ L, Filter.Tendsto x Filter.atTop (nhds L)

/-- Takeoff as the book describes it: accelerating growth. -/
def acceleratingTakeoff (x : Trajectory) : Prop :=
  ∃ N, ∀ n ≥ N, x (n + 1) - x n < x (n + 2) - x (n + 1)

/-- A wider takeoff: growth without bound, accelerating or not. -/
def unboundedGrowth (x : Trajectory) : Prop := ∀ B, ∃ n, B < x n

def coveredAsRead (x : Trajectory) : Prop :=
  extinct x ∨ recurrentCollapse x ∨ plateau x ∨ acceleratingTakeoff x

def coveredWide (x : Trajectory) : Prop :=
  extinct x ∨ recurrentCollapse x ∨ plateau x ∨ unboundedGrowth x

/-- Steady growth: the same gain every period. -/
def steady : Trajectory := fun n => n

theorem steady_not_extinct : ¬extinct steady := by
  rintro ⟨N, hN⟩
  have h := hN (N + 1) (by omega)
  simp only [steady] at h
  have : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  linarith

theorem steady_not_recurrent : ¬recurrentCollapse steady := by
  intro h
  obtain ⟨n, _, hn⟩ := h 0
  simp only [steady] at hn
  push_cast at hn
  linarith

theorem steady_not_plateau : ¬plateau steady := by
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop L hL

theorem steady_not_accelerating : ¬acceleratingTakeoff steady := by
  rintro ⟨N, hN⟩
  have h := hN N le_rfl
  simp only [steady] at h
  push_cast at h
  linarith

theorem not_exhaustive : ¬∀ x, coveredAsRead x := by
  intro h
  rcases h steady with h | h | h | h
  · exact steady_not_extinct h
  · exact steady_not_recurrent h
  · exact steady_not_plateau h
  · exact steady_not_accelerating h

/-- With takeoff widened to any unbounded growth, the four patterns cover every trajectory. -/
theorem wide_exhaustive : ∀ x, coveredWide x := by
  intro x
  by_cases hu : unboundedGrowth x
  · exact Or.inr (Or.inr (Or.inr hu))
  by_cases hr : recurrentCollapse x
  · exact Or.inr (Or.inl hr)
  simp only [unboundedGrowth, not_forall, not_exists, not_lt] at hu
  simp only [recurrentCollapse, not_forall, not_exists, not_and, not_lt] at hr
  obtain ⟨B, hB⟩ := hu
  obtain ⟨N, hN⟩ := hr
  refine Or.inr (Or.inr (Or.inl ?_))
  have hy : Monotone fun k => x (k + N) := monotone_nat_of_le_succ fun k => by
    have := hN (k + N) (by omega)
    simpa [show k + 1 + N = k + N + 1 by omega] using this
  have hbdd : BddAbove (Set.range fun k => x (k + N)) := ⟨B, by rintro _ ⟨k, rfl⟩; exact hB _⟩
  exact ⟨_, (Filter.tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciSup hy hbdd)⟩

/-! ## The eliminations -/

/-- If annihilation is likelier than a dark age and recovery, the dark age has under even odds. -/
theorem recurrent_unlikely (pR pE : ℝ) (h : pR < pE) (hsum : pR + pE ≤ 1) : pR < 1 / 2 := by
  linarith

/-- A plateau without new technology ends in conflict, which ends the plateau; if the conflict
is global, the end is extinction. -/
theorem plateau_unstable (Plateau NewTech Conflict Lasting Global Extinct : Prop)
    (h1 : Plateau ∧ ¬NewTech → Conflict) (h2 : Conflict → ¬Lasting)
    (h3 : Conflict ∧ Global → Extinct) :
    (Plateau ∧ ¬NewTech → ¬Lasting) ∧ (Plateau ∧ ¬NewTech ∧ Global → Extinct) :=
  ⟨fun h => h2 (h1 h), fun ⟨hp, ht, hg⟩ => h3 ⟨h1 ⟨hp, ht⟩, hg⟩⟩

/-- The disjunctive syllogism: four options, one ruled out, one folded into another. -/
theorem elimination (R P E T : Prop) (hcover : R ∨ P ∨ E ∨ T) (hR : ¬R) (hP : P → E) :
    (E ∨ T) ∧ (¬E → T) := by
  have h : E ∨ T := by
    rcases hcover with h | h | h | h
    · exact absurd h hR
    · exact Or.inl (hP h)
    · exact Or.inl h
    · exact Or.inr h
  exact ⟨h, fun hE => h.resolve_left hE⟩

/-- As read: from the book's premises, extinction ("nothing") and takeoff ("something") are
the two most likely scenarios, in particular takeoff is likelier than recurrent collapse. -/
def twoMostLikelyFollows : Prop :=
  ∀ pR pP pE pT : ℝ, 0 ≤ pR → 0 ≤ pP → 0 ≤ pE → 0 ≤ pT → pR + pP + pE + pT = 1 →
    pR < pE → pP = 0 → pR < pT

theorem two_most_likely_refuted : ¬twoMostLikelyFollows := by
  intro h
  have := h 0.3 0 0.6 0.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl
  norm_num at this

/-- Repair: add the premise the text leaves out (takeoff likelier than recurrent collapse);
then extinction and takeoff each beat both other scenarios. -/
def twoMostLikelyRepaired : Prop :=
  ∀ pR pP pE pT : ℝ, 0 ≤ pR → 0 ≤ pP → 0 ≤ pE → 0 ≤ pT → pR + pP + pE + pT = 1 →
    pR < pE → pP = 0 → pR < pT → pR < pE ∧ pR < pT ∧ pP < pE ∧ pP ≤ pT

theorem two_most_likely_repaired : twoMostLikelyRepaired := by
  intro pR pP pE pT h0 _ _ hT _ hRE hP hRT
  subst hP
  exact ⟨hRE, hRT, by linarith, hT⟩

/-! ## Definitions -/

/-- A state can be known to be better without being describable. -/
def betterButUndescribed : Prop :=
  ∃ (State : Type) (describable : Set State) (value : State → ℝ) (now s : State),
    now ∈ describable ∧ s ∉ describable ∧ value now < value s

theorem better_but_undescribed : betterButUndescribed :=
  ⟨Bool, {false}, fun b => if b then 1 else 0, false, true, rfl, by simp, by norm_num⟩

/-- The Singularity: a takeoff that passes the current limit `U` of our understanding. -/
def singularity (U : ℝ) (x : Trajectory) : Prop := acceleratingTakeoff x ∧ ∃ n, U < x n

/-- However long an exponential record runs, it can stop the period after. -/
theorem trend_can_stop (N : ℕ) :
    ∃ y : Trajectory, (∀ n ≤ N, y n = 2 ^ n) ∧ ∀ n ≥ N, y n = 2 ^ N :=
  ⟨fun n => 2 ^ min n N, fun n hn => by simp [Nat.min_eq_left hn],
    fun n hn => by simp [Nat.min_eq_right hn]⟩

/-- If effort raises the chance of takeoff, and takeoff is better than the alternative,
effort raises the expected outcome. -/
theorem work_pays (p q vT vE : ℝ) (hq : p < q) (hv : vE < vT) :
    p * vT + (1 - p) * vE < q * vT + (1 - q) * vE := by
  nlinarith

/-- Every moment is unique, in every world, including one with no Singularity. -/
def singularWordplay : Prop :=
  (∀ t : ℕ, ∃! s : ℕ, s = t) ∧ ∃ x : Trajectory, ∀ U, ¬singularity U x

theorem singular_wordplay : singularWordplay := by
  refine ⟨fun t => ⟨t, rfl, fun s h => h⟩, fun _ => 0, fun U ⟨⟨N, hN⟩, _⟩ => ?_⟩
  have := hN N le_rfl
  simp at this

/-! ## Consistency of the Conclusion's premises -/

structure Outlook where
  pR : ℝ
  pP : ℝ
  pE : ℝ
  pT : ℝ

def Outlook.valid (o : Outlook) : Prop :=
  0 ≤ o.pR ∧ 0 ≤ o.pP ∧ 0 ≤ o.pE ∧ 0 ≤ o.pT ∧ o.pR + o.pP + o.pE + o.pT = 1

def conPremises (o : Outlook) (horizon : ℝ) (x : Trajectory) (pIdle pWork : ℝ)
    (Plateau NewTech Conflict Lasting Global Extinct : Prop) : Prop :=
  o.valid ∧ o.pR < o.pE ∧ o.pP = 0 ∧ o.pR < o.pT ∧
  20 ≤ horizon ∧ horizon ≤ 30 ∧
  acceleratingTakeoff x ∧ unboundedGrowth x ∧ pIdle < pWork ∧
  (Plateau ∧ ¬NewTech → Conflict) ∧ (Conflict → ¬Lasting) ∧ (Conflict ∧ Global → Extinct) ∧
  Plateau ∧ ¬NewTech

theorem con_consistent : ∃ o horizon x pIdle pWork,
    ∃ Plateau NewTech Conflict Lasting Global Extinct : Prop,
      conPremises o horizon x pIdle pWork Plateau NewTech Conflict Lasting Global Extinct := by
  refine ⟨⟨0.1, 0, 0.45, 0.45⟩, 25, fun n => 2 ^ n, 0.2, 0.5,
    True, False, True, False, True, True, ?_⟩
  unfold conPremises Outlook.valid
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, rfl,
    by norm_num, by norm_num, by norm_num, ⟨0, fun n _ => ?_⟩,
    fun B => pow_unbounded_of_one_lt B (by norm_num), by norm_num,
    fun _ => trivial, fun _ h => h, fun _ => trivial, trivial, id⟩
  have h := pow_pos (by norm_num : (0 : ℝ) < 2) n
  ring_nf
  linarith

/-! ## The ledger -/

open ZeroToLean in
def ledger : List Claim := [
  { id := "con.planning-horizon", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "No founder, however farsighted, can plan more than 20 to 30 years ahead.",
    kind := .argument,
    reading := "Checked against Chapter 14, where founders 'plan ahead for decades'. 'Decades' read as at least 20 years; 'many decades' (40 or more) would conflict. A horizon satisfying both chapters is exhibited.",
    prop := (∃ h : ℝ, 20 ≤ h ∧ h ≤ 30) ∧ ¬∃ h : ℝ, 40 ≤ h ∧ h ≤ 30,
    verdict := .witnessed ⟨⟨25, by norm_num, by norm_num⟩, fun ⟨h, h1, h2⟩ => by linarith⟩,
    note := "Consistent with Chapter 14 only if 'decades' means two or three." },
  { id := "con.broad-contours", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "We know nothing specific about the distant future, but we can make out its broad contours.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "con.four-patterns", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "Nick Bostrom describes four possible patterns for humanity's future: recurrent collapse, plateau, extinction and takeoff.",
    kind := .framework,
    reading := "Recorded as a framework: four distinct patterns, each modeled in this file as a property of a development trajectory.",
    prop := True, verdict := .premise },
  { id := "con.four-exhaustive", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "Which of the four will it be?",
    kind := .framework,
    reading := "The question presupposes that the four cover every future. Test with the book's descriptions: extinction (nothing from some point), recurrent collapse (declines keep recurring), plateau (settling toward a level), takeoff ('accelerating takeoff'). Repair: takeoff read as any unbounded growth.",
    prop := ∀ x : Trajectory, coveredAsRead x,
    verdict := .repaired (∀ x : Trajectory, coveredWide x) not_exhaustive wide_exhaustive,
    flaw := some .falseDilemma, minor := true,
    note := "Read strictly, steady linear growth fits none of the four. Over the very long run the chapter considers, any unbounded growth ends far from the present, so reading takeoff as unbounded growth matches the text and closes the gap." },
  { id := "con.ancient-cycle", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "The ancients saw history as an endless alternation of prosperity and ruin; only recently have people hoped to escape misfortune for good.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "con.plateau-conventional", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "Conventional wisdom assumes the world will converge to a plateau like today's richest countries, so the future will look much like the present.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "con.extinction-fear", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "In an interconnected world with unprecedented weapons, it is hard not to ask whether a large disaster could be contained; this fuels fear of a collapse we would not survive.",
    kind := .empirical,
    reading := "Recorded as an assumption. It supplies the step 'a global conflict ends in extinction' used in con.plateau-unstable.",
    prop := True, verdict := .premise },
  { id := "con.takeoff-defined", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "The fourth possibility, accelerating takeoff toward a much better future, is the hardest to imagine; any form it took would be so different from the present as to defy description.",
    kind := .definition,
    reading := "'Defies description' read as: the state is outside what we can describe. 'Much better' read as: its value is higher. Test whether both can hold: a state with both properties is exhibited.",
    prop := betterButUndescribed,
    verdict := .witnessed better_but_undescribed,
    note := "Consistent: one can know a state ranks higher without being able to describe it, so calling an indescribable future 'much better' is not self-defeating." },
  { id := "con.recurrent-unlikely", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "Recurrent collapse seems unlikely: knowledge is so widespread that complete annihilation would be likelier than a long dark age followed by recovery.",
    kind := .argument,
    reading := "Probabilities: recurrent collapse below extinction, and the two together at most 1.",
    prop := ∀ pR pE : ℝ, pR < pE → pR + pE ≤ 1 → pR < 1 / 2,
    verdict := .proved recurrent_unlikely,
    note := "Valid in this weak form: the comparison shows recurrent collapse has under even odds. It does not show it is less likely than takeoff; see con.two-most-likely." },
  { id := "con.extinction-no-future", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "If humanity goes extinct, there is no human future left to think about.",
    kind := .definition,
    reading := "Recorded as an assumption. It sets extinction aside as not worth planning for; it does not show extinction will not happen.",
    prop := True, verdict := .premise },
  { id := "con.future-defined", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "If the future is a time that looks different from the present, most people expect no future at all, only more globalization, convergence and sameness.",
    kind := .definition,
    reading := "Recorded as a definition. Future: a level of development different from the present one. A plateau already reached keeps every later period at the present level, so by this definition it has no future, which is immediate.",
    prop := True, verdict := .premise,
    note := "True by the stipulated definition. 'No future' here means 'no change', not extinction; the text later calls both 'nothing', but its argument that a plateau ends in extinction (con.plateau-unstable) does not rely on the pun." },
  { id := "con.plateau-competition", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "Even if a global plateau were possible, economic competition in it would be more intense than ever for every person and firm.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "con.plateau-unstable", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "With competition for scarce resources, a plateau cannot last indefinitely: without new technology, stagnation will likely erupt into conflict, and a global conflict collapses stagnation into extinction.",
    kind := .argument,
    reading := "Premises: plateau without new technology leads to conflict; conflict ends the plateau; a global conflict ends in extinction. 'Likely' and 'hard to see' are dropped.",
    prop := ∀ Plateau NewTech Conflict Lasting Global Extinct : Prop,
      (Plateau ∧ ¬NewTech → Conflict) → (Conflict → ¬Lasting) → (Conflict ∧ Global → Extinct) →
      (Plateau ∧ ¬NewTech → ¬Lasting) ∧ (Plateau ∧ ¬NewTech ∧ Global → Extinct),
    verdict := .proved plateau_unstable,
    note := "Valid. The plateau's end follows from the first two premises; extinction follows only if the conflict is global. A conflict that is not global could lead to recurrent collapse instead, which the text judged less likely than extinction." },
  { id := "con.elimination", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "With the other three set aside, what remains is the fourth: new technology that makes the future much better.",
    kind := .argument,
    reading := "Disjunctive syllogism: one of the four happens; recurrent collapse is ruled out; a plateau turns into extinction. Conclusion: extinction or takeoff, and takeoff if extinction is set aside.",
    prop := ∀ R P E T : Prop, R ∨ P ∨ E ∨ T → ¬R → (P → E) → (E ∨ T) ∧ (¬E → T),
    verdict := .proved elimination,
    note := "Valid, but it is only as strong as its premises: the four must be exhaustive (con.four-exhaustive fails for steady growth), and recurrent collapse is only 'unlikely', not ruled out. 'Leaves' must mean 'leaves as the only good option'; extinction is set aside, not eliminated, which the text itself admits with 'nothing or something'." },
  { id := "con.two-most-likely", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "What matters most is today's stark choice between the two likeliest scenarios: nothing or something.",
    kind := .argument,
    reading := "'Nothing' = extinction (with the failed plateau folded in); 'something' = takeoff. The text's premises: recurrent collapse is less likely than extinction, and a plateau does not last. Being the two most likely needs takeoff to beat recurrent collapse too.",
    prop := twoMostLikelyFollows,
    verdict := .repaired twoMostLikelyRepaired two_most_likely_refuted two_most_likely_repaired,
    flaw := some .nonSequitur,
    note := "The text compares recurrent collapse only with extinction, never with takeoff. Counter-model: extinction 60%, recurrent collapse 30%, takeoff 10% meets every stated premise, yet the two most likely are extinction and recurrent collapse. Add the unstated premise that takeoff is likelier than recurrent collapse and the ranking follows." },
  { id := "con.singularity-defined", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "The most dramatic version of takeoff is the Singularity: the imagined result of technologies so powerful that they transcend the current limits of our understanding.",
    kind := .definition,
    reading := "Recorded as a definition. Modeled in this file as an accelerating takeoff that passes the current limit U of what we understand, so it is a kind of takeoff by construction.",
    prop := True, verdict := .premise },
  { id := "con.kurzweil-trends", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "Kurzweil extrapolates Moore's law and other exponential trends to call the Singularity near and inevitable; but however many trends we trace, the future will not happen on its own.",
    kind := .argument,
    reading := "A trend is a record of past values. Test: does any finite exponential record fix what comes next? For every record length, a trajectory is exhibited that matches the record and then stops growing.",
    prop := ∀ N : ℕ, ∃ y : Trajectory, (∀ n ≤ N, y n = 2 ^ n) ∧ ∀ n ≥ N, y n = 2 ^ N,
    verdict := .witnessed trend_can_stop,
    note := "The book is right against the inference: any exponential record, however long, is consistent with growth stopping in the next period, so trends cannot make the Singularity inevitable." },
  { id := "con.up-to-us", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "It is up to us: we cannot take a better future for granted, so we need to work to create it today.",
    kind := .argument,
    reading := "Unstated premise: effort raises the chance of takeoff (from p to q). Takeoff is valued above the alternative.",
    prop := ∀ p q vT vE : ℝ, p < q → vE < vT → p * vT + (1 - p) * vE < q * vT + (1 - q) * vE,
    verdict := .proved work_pays,
    note := "Valid once the premise that work changes the odds is added; the text treats it as obvious ('it's up to us')." },
  { id := "con.singular-wordplay", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "Whether we reach the Singularity matters less than seizing the unique chances in our own working lives: everything important to us, down to this very moment, is singular.",
    kind := .definition,
    reading := "'Singular' here means one of a kind. Every moment is unique in every possible world; a world with no Singularity is exhibited, and its moments are still one of a kind.",
    prop := singularWordplay,
    verdict := .witnessed singular_wordplay,
    note := "A deliberate pun on 'Singularity'. In the 'unique' sense the claim is true of everything, so it cannot fail; no inference in the text depends on it, so no flaw is recorded." },
  { id := "con.our-task", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "Our task is to find singular ways to make new things that make the future better, to go from 0 to 1; the first step is to think for yourself and see the world anew.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "con.consistent", chapter := .conclusion, section_ := "Stagnation or Singularity?",
    text := "The Conclusion's premises can all hold together.",
    kind := .argument,
    reading := "One model is exhibited: probabilities for the four scenarios with recurrent collapse below extinction and below takeoff (the repaired premise) and no lasting plateau; a founder horizon of 20 to 30 years; a possible accelerating, unbounded takeoff; effort that raises its chance; and the plateau chain, with a world in which a plateau without new technology turns to conflict.",
    prop := ∃ o horizon x pIdle pWork, ∃ Plateau NewTech Conflict Lasting Global Extinct : Prop,
      conPremises o horizon x pIdle pWork Plateau NewTech Conflict Lasting Global Extinct,
    verdict := .witnessed con_consistent }
]

end ZeroToLean.Conclusion
