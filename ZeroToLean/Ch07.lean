import Mathlib
import ZeroToLean.Core

/-!
# Chapter 7: Follow the Money

Concepts: compounding and the Matthew effect, the 80-20 rule, the power law and when the top
item outweighs all the rest, venture funds (carry, the J-curve), Founders Fund's results,
Rule 1 ("only invest in companies that could return the whole fund") and Rule 2 ("there can't
be any other rules"), the Instagram arithmetic, why the power law is hard to see, and what the
power law means for careers ("life is not a portfolio").
-/

namespace ZeroToLean.Ch07

open Finset

/-! ## Money makes money -/

/-- Compounding at a common rate: the absolute gap grows, but the ratio stays fixed. -/
theorem compounding (a b r : ℝ) (hab : b < a) (hr : 0 < r) (n : ℕ) :
    (a - b) * (1 + r) ^ n < (a - b) * (1 + r) ^ (n + 1) ∧
    a * (1 + r) ^ n / (b * (1 + r) ^ n) = a / b := by
  constructor
  · apply mul_lt_mul_of_pos_left _ (by linarith)
    rw [pow_succ]
    have := pow_pos (show (0 : ℝ) < 1 + r by linarith) n
    nlinarith
  · exact mul_div_mul_right _ _ (pow_pos (by linarith) n).ne'

/-! ## Concentration and the power law -/

/-- As stated ("the law of the universe"): every quantity shows 80-20 concentration. Here `x` is
the average holding of a member of the top fifth and `y` that of the other four fifths, so the
top fifth's share is `x / (x + 4y)`. -/
def concentrationEverywhere : Prop := ∀ x y : ℝ, 0 < y → y ≤ x → 4 / 5 ≤ x / (x + 4 * y)

theorem concentration_refuted : ¬concentrationEverywhere := by
  intro h
  have := h 1 1 one_pos le_rfl
  norm_num at this

/-- What 80-20 takes: the top fifth's average must be at least 16 times the rest's; a quantity
whose values lie within a factor of 2 gives the top fifth at most a third. -/
def concentrationNeedsSpread : Prop :=
  ∀ x y : ℝ, 0 < y → 0 ≤ x →
    (4 / 5 ≤ x / (x + 4 * y) ↔ 16 * y ≤ x) ∧ (x ≤ 2 * y → x / (x + 4 * y) ≤ 1 / 3)

theorem concentration_repaired : concentrationNeedsSpread := by
  intro x y hy hx
  have hpos : 0 < x + 4 * y := by linarith
  refine ⟨?_, fun h2 => ?_⟩
  · rw [le_div_iff₀ hpos]
    constructor <;> intro h <;> linarith
  · rw [div_le_iff₀ hpos]
    linarith

/-- Rank-size power law with whole-number exponent `a`: the item of rank `k + 1` has size
`1 / (k + 1) ^ a`. `a = 1` is Zipf's law. -/
noncomputable def rankSize (a : ℕ) (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) ^ a

/-- As the chapter's examples use it: under any power law, the largest item outweighs all the
others combined, however many there are. -/
def topDominatesUnderAnyPowerLaw : Prop :=
  ∀ a : ℕ, 0 < a → ∀ n : ℕ, ∑ k ∈ range n, rankSize a (k + 1) ≤ rankSize a 0

/-- Zipf: 1/2 + 1/3 + 1/4 > 1, so four items already break it. -/
theorem zipf_counter : ¬topDominatesUnderAnyPowerLaw := by
  intro h
  have := h 1 one_pos 3
  simp [rankSize, sum_range_succ] at this
  norm_num at this

theorem inv_sq_tail (n : ℕ) : ∑ k ∈ range n, 1 / ((k : ℝ) + 2) ^ 2 ≤ 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have key : 1 / ((n : ℝ) + 2) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    have e : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [e]
    linarith

/-- Each item at least `ρ ≥ 2` times the next: each outweighs all smaller ones combined. -/
theorem geom_top_dominates (ρ : ℝ) (hρ : 2 ≤ ρ) (n : ℕ) : ∑ i ∈ range n, ρ ^ i ≤ ρ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have : 0 ≤ ρ ^ n := pow_nonneg (by linarith) n
    nlinarith [mul_le_mul_of_nonneg_left hρ this]

/-- With a steep law (exponent 2, or geometric decay by a factor of at least 2) the top item
outweighs the rest for any number of items. -/
def topDominatesSteep : Prop :=
  (∀ n : ℕ, ∑ k ∈ range n, rankSize 2 (k + 1) ≤ rankSize 2 0) ∧
  (∀ ρ : ℝ, 2 ≤ ρ → ∀ n : ℕ, ∑ i ∈ range n, ρ ^ i ≤ ρ ^ n)

theorem steep_holds : topDominatesSteep := by
  refine ⟨fun n => ?_, geom_top_dominates⟩
  have h1 : ∑ k ∈ range n, rankSize 2 (k + 1) = ∑ k ∈ range n, 1 / ((k : ℝ) + 2) ^ 2 :=
    sum_congr rfl fun k _ => by
      unfold rankSize
      push_cast
      ring
  have h2 : rankSize 2 0 = 1 := by simp [rankSize]
  rw [h1, h2]
  have := inv_sq_tail n
  have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-! ## Venture funds -/

/-- The manager's cut: 20% of gains, nothing on losses. -/
noncomputable def carry (profit : ℝ) : ℝ := 1 / 5 * max profit 0

theorem carry_facts :
    (∀ p : ℝ, p ≤ 0 → carry p = 0) ∧ (∀ p : ℝ, 0 ≤ p → p - carry p = 4 / 5 * p) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · simp [carry, max_eq_right hp]
  · simp only [carry, max_eq_left hp]
    ring

/-- As stated: if most startups fail (each succeeds with chance `p < 1/2`), most funds fail.
A fund of `n` independent deals fails only if every deal fails. -/
def mostFundsFailAsStated : Prop := ∀ (p : ℝ) (n : ℕ), 0 ≤ p → p < 1 / 2 → 1 / 2 < (1 - p) ^ n

theorem mostFundsFail_refuted : ¬mostFundsFailAsStated := by
  intro h
  have := h (2 / 5) 2 (by norm_num) (by norm_num)
  norm_num at this

/-- With the missing premise (fund-returners are rare: `n * p < 1/2`), most funds fail. -/
def mostFundsFailIfHitsRare : Prop :=
  ∀ (p : ℝ) (n : ℕ), 0 ≤ p → p ≤ 1 → (n : ℝ) * p < 1 / 2 → 1 / 2 < (1 - p) ^ n

theorem mostFundsFail_repaired : mostFundsFailIfHitsRare := by
  intro p n hp0 hp1 h
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) n
  rw [show (1 : ℝ) + -p = 1 - p by ring] at this
  nlinarith

/-- Rule 1 for `n` equal positions in a fund of size `F`: a position with multiple `m` can
return the whole fund exactly when `m ≥ n`. -/
theorem rule1_iff (F m : ℝ) (n : ℕ) (hF : 0 < F) (hn : 0 < n) : F ≤ F / n * m ↔ (n : ℝ) ≤ m := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, le_div_iff₀ hn']
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- In the "normal" picture (no deal returns more than 4x), no position in a fund of 5 or more
equal positions can return the fund. -/
theorem thin_tails_no_fund_returner (F m : ℝ) (n : ℕ) (hF : 0 < F) (hn : 5 ≤ n) (hm : m ≤ 4) :
    F / n * m < F := by
  have hn0 : 0 < n := by omega
  by_contra h
  have := (rule1_iff F m n hF hn0).mp (not_lt.mp h)
  have : (5 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- As stated ("spray and pray"): adding independent deals raises the chance that every deal
flops. -/
def moreDealsMoreFlops : Prop := ∀ (p : ℝ) (n : ℕ), 0 < p → p < 1 → (1 - p) ^ n ≤ (1 - p) ^ (n + 1)

theorem moreDealsMoreFlops_refuted : ¬moreDealsMoreFlops := by
  intro h
  have := h (1 / 2) 0 (by norm_num) (by norm_num)
  norm_num at this

/-- With the missing premise (a fixed amount of attention `a` split over `n` deals, each deal's
chance of being the winner proportional to its share): the chance that all deals flop is at
least the chance with one focused deal. -/
def attentionSplit : Prop := ∀ (a : ℝ) (n : ℕ), 0 < n → 0 ≤ a → a ≤ 1 → 1 - a ≤ (1 - a / n) ^ n

theorem attentionSplit_holds : attentionSplit := by
  intro a n hn ha0 ha1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (-2 : ℝ) ≤ -(a / n) := by
    have : a / n ≤ 1 := by
      rw [div_le_iff₀ hn']
      nlinarith
    linarith
  have := one_add_mul_le_pow hx n
  have e1 : (1 : ℝ) + -(a / n) = 1 - a / n := by ring
  have e2 : (n : ℝ) * -(a / n) = -a := by field_simp
  rw [e1, e2] at this
  linarith

/-- Rule 2 read literally: the set of rules contains Rule 1 and Rule 2, and Rule 2 says the set
holds no rule but Rule 1. -/
def rule2Literal : Prop :=
  ∃ (R : Type) (rules : Set R) (r1 r2 : R), r2 ≠ r1 ∧ r1 ∈ rules ∧ r2 ∈ rules ∧ rules ⊆ {r1}

theorem rule2Literal_refuted : ¬rule2Literal := by
  rintro ⟨R, rules, r1, r2, hne, -, h2, hsub⟩
  exact hne (hsub h2)

/-- Rule 2 read as a rule about rules: no other rule for choosing investments. -/
def rule2TwoLevels : Prop :=
  ∃ (R : Type) (selection metaRules : Set R) (r1 r2 : R),
    r2 ≠ r1 ∧ r1 ∈ selection ∧ r2 ∈ metaRules ∧ selection ⊆ {r1}

theorem rule2TwoLevels_holds : rule2TwoLevels :=
  ⟨Bool, {true}, {false}, true, false, by decide, rfl, rfl, fun _ h => h⟩

/-- Why restrictiveness matters for Rule 2: if Rule 1 leaves `k` candidates and a second,
unrelated rule rejects each with chance `r`, the chance it leaves none is `r ^ k`, which is
larger the fewer candidates Rule 1 leaves. -/
theorem second_rule_costlier (r : ℝ) (j k : ℕ) (h0 : 0 < r) (h1 : r < 1) (hjk : j < k) :
    r ^ k < r ^ j :=
  pow_lt_pow_right_of_lt_one₀ h0 h1 hjk

/-! ## Revenue against GDP -/

/-- Reading revenue over GDP as a share of the economy: in any economy where firms buy inputs
from each other (GDP = the sum of value added, revenue minus purchased inputs), the firms'
revenues add up to at most GDP, as shares of output must. -/
def revenueSharesAddUp : Prop :=
  ∀ (n : ℕ) (rev inputs : Fin n → ℝ), (∀ i, 0 ≤ inputs i ∧ inputs i ≤ rev i) →
    ∑ i, rev i ≤ ∑ i, (rev i - inputs i)

/-- Two firms: one sells 50 of inputs to the other, which sells 100 to consumers. -/
theorem revenueSharesAddUp_refuted : ¬revenueSharesAddUp := by
  intro h
  have := h 2 ![50, 100] ![0, 50] (by intro i; fin_cases i <;> norm_num)
  norm_num [Fin.sum_univ_two] at this

/-! ## Seeing the power law over time -/

theorem exp_beats_linear (g : ℝ) (hg : 0 < g) (t : ℕ) (ht : 2 ≤ t) : 1 + g * t < (1 + g) ^ t := by
  induction t, ht using Nat.le_induction with
  | base =>
    norm_num
    nlinarith [mul_pos hg hg]
  | succ t ht ih =>
    push_cast
    rw [pow_succ]
    have h1 : 0 < 1 + g := by linarith
    have h2 : (0 : ℝ) ≤ t := by positivity
    nlinarith [mul_lt_mul_of_pos_right ih h1, mul_nonneg (mul_nonneg hg.le hg.le) h2]

/-- Faster exponential growth eventually beats any fixed multiple of slower growth. -/
theorem eventually_dominates (a b K : ℝ) (hb : 0 < b) (hab : b < a) : ∃ t : ℕ, K * b ^ t < a ^ t := by
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt K (show 1 < a / b by rw [lt_div_iff₀ hb]; linarith)
  refine ⟨t, ?_⟩
  rw [div_pow, lt_div_iff₀ (pow_pos hb t)] at ht
  exact ht

/-! ## What to do with the power law -/

/-- A person's time: shares `t i` of one life, summing to at most 1. If each venture needs at
least `θ` of it to work, at most `1 / θ` ventures can run. -/
theorem time_budget (n : ℕ) (θ : ℝ) (t : Fin n → ℝ) (hsum : ∑ i, t i ≤ 1) (hθ : ∀ i, θ ≤ t i) :
    (n : ℝ) * θ ≤ 1 := by
  have : ∑ _i : Fin n, θ ≤ ∑ i, t i := sum_le_sum fun i _ => hθ i
  simp at this
  linarith

theorem one_venture_at_a_time :
    ∃ θ : ℝ, 1 / 2 < θ ∧ ∀ (n : ℕ) (t : Fin n → ℝ), ∑ i, t i ≤ 1 → (∀ i, θ ≤ t i) → n ≤ 1 := by
  refine ⟨3 / 5, by norm_num, fun n t hs ht => ?_⟩
  have h := time_budget n (3 / 5) t hs ht
  have : (n : ℝ) < 2 := by linarith
  have : n < 2 := by exact_mod_cast this
  omega

/-! ## Chapter model -/

def consistentModel : Prop :=
  ∃ (fb pal rest F m a θ : ℝ),
    (0 ≤ rest ∧ pal + rest ≤ fb ∧ rest ≤ pal) ∧
    (2 * F ≤ fb + pal + rest ∧ F ≤ fb) ∧
    (0 < F ∧ F ≤ F / (6 : ℕ) * m ∧ 4 < m) ∧
    (0 ≤ a ∧ a ≤ 1 ∧ 1 - a ≤ (1 - a / (6 : ℕ)) ^ 6) ∧
    (1 / 2 < θ ∧ θ ≤ 1) ∧
    rule2TwoLevels ∧
    (78000000 : ℝ) / 250000 = 312

theorem consistent_holds : consistentModel := by
  refine ⟨64, 16, 5, 6, 10, 1 / 2, 3 / 5, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, rule2TwoLevels_holds, by norm_num⟩
  exact ⟨by norm_num, by norm_num, attentionSplit_holds (1 / 2) 6 (by norm_num) (by norm_num) (by norm_num)⟩

/-! ## The ledger -/

open ZeroToLean in
def ledger : List Claim := [
  -- Follow the Money (opening)
  { id := "ch07.money-makes-money", chapter := .ch 7, section_ := "Follow the Money",
    text := "Money makes money: to those who have, more will be given (Matthew 25:29); never underestimate compound growth.",
    kind := .argument,
    reading := "Compounding at a common rate r: the absolute gap between a richer and a poorer holder grows every period, but the ratio between them stays fixed.",
    prop := ∀ a b r : ℝ, 0 < b → b < a → 0 < r → ∀ n : ℕ,
      (a - b) * (1 + r) ^ n < (a - b) * (1 + r) ^ (n + 1) ∧ a * (1 + r) ^ n / (b * (1 + r) ^ n) = a / b,
    verdict := .proved fun a b r _ hab hr n => compounding a b r hab hr n,
    note := "Compounding alone does not make shares more unequal; the verse's 'even what they have will be taken' (shrinking for the poor) and differing rates are what produce the extreme skew the chapter describes." },
  { id := "ch07.einstein-apocryphal", chapter := .ch 7, section_ := "Follow the Money",
    text := "The compound-interest quotes attributed to Einstein are apocryphal, and the misattribution itself shows him earning interest on his reputation.",
    kind := .empirical, reading := "A historical claim plus a joke; recorded as given.",
    prop := True, verdict := .premise },
  { id := "ch07.few-are-quoted", chapter := .ch 7, section_ := "Follow the Money",
    text := "Most sayings are forgotten while a few people, like Einstein and Shakespeare, are quoted constantly; small minorities often achieve outsized results.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch07.pareto-80-20", chapter := .ch 7, section_ := "Follow the Money",
    text := "Pareto found that 20% of the people owned 80% of the land in Italy, as 20% of his peapods gave 80% of the peas.",
    kind := .numeric,
    reading := "Pareto's figures are taken as given. What an 80-20 split implies, for any population N and total T: the top fifth's average holding is 4 times the overall average and 16 times the average of the other four fifths.",
    prop := ∀ N T : ℝ, 0 < N → 0 < T →
      (4 / 5 * T / (1 / 5 * N)) / (1 / 5 * T / (4 / 5 * N)) = 16 ∧ (4 / 5 * T / (1 / 5 * N)) / (T / N) = 4,
    verdict := .proved fun N T hN hT => by
      constructor
      · field_simp
        ring
      · field_simp },
  { id := "ch07.pareto-history", chapter := .ch 7, section_ := "Follow the Money",
    text := "Pareto made this discovery in 1906, and it became the Pareto principle or 80-20 rule.",
    kind := .empirical, reading := "Historical claim; recorded as given.",
    prop := True, verdict := .premise },
  { id := "ch07.earthquakes", chapter := .ch 7, section_ := "Follow the Money",
    text := "The most destructive earthquakes are many times more powerful than all smaller earthquakes combined.",
    kind := .empirical,
    reading := "Recorded as an assumption. 'Earthquakes' (plural) read as the largest group, not the single largest.",
    prop := True, verdict := .premise,
    note := "Outside the book: under the usual Gutenberg-Richter law (b near 1) a rough calculation gives the single largest quake about half the energy of all smaller ones; the statement holds for the largest few dozen taken together." },
  { id := "ch07.cities", chapter := .ch 7, section_ := "Follow the Money",
    text := "The biggest cities dwarf all mere towns put together.",
    kind := .empirical,
    reading := "Recorded as an assumption; tested against the power law usually reported for cities in ch07.top-dominates-rest.",
    prop := True, verdict := .premise,
    note := "Under Zipf's law (city k has size 1/k), the usual power law for cities, towns together outweigh the largest city once there are four places; see ch07.top-dominates-rest." },
  { id := "ch07.monopolies-capture", chapter := .ch 7, section_ := "Follow the Money",
    text := "Monopoly businesses capture more value than millions of undifferentiated competitors.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch07.power-law-name", chapter := .ch 7, section_ := "Follow the Money",
    text := "The power law is so named because exponential equations describe severely unequal distributions.",
    kind := .definition,
    reading := "A power law is a rank-size rule: the item of rank k has size proportional to 1/k^a. 'Exponential equations' read as 'equations with an exponent'. The definition is coherent: sizes fall strictly with rank.",
    prop := ∀ k : ℕ, rankSize 1 (k + 1) < rankSize 1 k,
    verdict := .proved fun k => by
      unfold rankSize
      push_cast
      apply div_lt_div_of_pos_left one_pos (by positivity)
      simp,
    note := "Strictly, the name comes from the power function x^(−a), not from exponential functions; read loosely, nothing in the chapter's arguments depends on the slip." },
  { id := "ch07.top-dominates-rest", chapter := .ch 7, section_ := "Follow the Money",
    text := "In this pattern a small few radically outstrip all rivals: the biggest quakes beat all smaller ones combined, the biggest cities dwarf all towns together, and in venture the best investment beats the rest of the fund.",
    kind := .argument,
    reading := "The principle the examples share: under a power law, the largest item outweighs all others combined. Tested on rank-size laws 1/k^a. Zipf (a = 1) fails with four items (1/2 + 1/3 + 1/4 > 1). It holds for any number of items when a = 2, or when each item is at least twice the next.",
    prop := topDominatesUnderAnyPowerLaw,
    verdict := .repaired topDominatesSteep zipf_counter steep_holds,
    flaw := some .equivocation, minor := true,
    note := "The book uses 'power law' both for the rank-size family and for 'the top outweighs the rest combined', which only steep laws give (Zipf does not). The venture fact is offered as data, so this is loose terminology, not a bad inference." },
  { id := "ch07.law-of-universe", chapter := .ch 7, section_ := "Follow the Money",
    text := "The power law is the law of the universe; it surrounds us everywhere, and we do not live in a normal world.",
    kind := .argument,
    reading := "As stated, every quantity shows the 80-20 kind of concentration. Here x is the top fifth's average and y the rest's. Equal values refute it. What 80-20 takes: the top fifth's average at least 16 times the rest's; any quantity whose values lie within a factor of 2 (adult heights, say) gives the top fifth at most a third.",
    prop := concentrationEverywhere,
    verdict := .repaired concentrationNeedsSpread concentration_refuted concentration_repaired,
    flaw := some .hastyGeneralization,
    note := "Three skewed examples do not make every quantity skewed; many are close to normal. The chapter's advice needs only that company values and career payoffs are heavy-tailed, which is a narrower claim." },
  -- The Power Law of Venture Capital
  { id := "ch07.vc-definition", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "Venture capitalists pool money from institutions and wealthy people into a fund, back early-stage companies, and take a cut of the returns, usually 20%; funds usually last 10 years.",
    kind := .definition,
    reading := "Carry read as 20% of gains and nothing on losses; investors then keep 80% of any gain.",
    prop := (∀ p : ℝ, p ≤ 0 → carry p = 0) ∧ (∀ p : ℝ, 0 ≤ p → p - carry p = 4 / 5 * p),
    verdict := .proved carry_facts },
  { id := "ch07.j-curve", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "Most venture-backed companies fail, usually early, so a fund typically loses money at first and hopes to break even and more once winners take off.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch07.most-funds-fail", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "For most funds the takeoff never happens: most startups fail, and most funds fail with them.",
    kind := .argument,
    reading := "Recorded as an assumption: two reported facts, not an inference from the first to the second. Read as an inference it would not follow on its own: a fund of n independent deals fails only if every deal fails, so with a 40% chance per deal a two-deal fund fails only 36% of the time (theorem mostFundsFail_refuted). It follows once fund-returners are rare, n × p < 1/2 (theorem mostFundsFail_repaired).",
    prop := True, verdict := .premise,
    note := "Recorded as given: most startups fail and most funds fail with them. The link a reader might want, that fund-returning winners are rare, comes from the chapter itself under Rule 1." },
  { id := "ch07.underestimate-difference", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "Even seasoned investors know companies differ but underestimate how much.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch07.normal-expectation", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "The error is to expect normally distributed returns: bad companies fail, middling ones stay flat, good ones return 2x or 4x, and winners offset losers.",
    kind := .argument,
    reading := "In that picture no deal returns more than 4x. Then in a fund of 5 or more equal positions no single position can return the fund, so Rule 1 only makes sense if returns are far more skewed.",
    prop := ∀ (F m : ℝ) (n : ℕ), 0 < F → 5 ≤ n → m ≤ 4 → F / n * m < F,
    verdict := .proved fun F m n hF hn hm => thin_tails_no_fund_returner F m n hF hn hm },
  { id := "ch07.spray-and-pray", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "Spray and pray usually yields a portfolio of flops with no hits; focusing on diversification makes you miss the rare great companies.",
    kind := .argument,
    reading := "As stated: adding deals raises the chance that every deal flops. With independent deals of fixed quality it lowers it ((1 − p)^n falls with n). It holds if diversifying lowers each deal's chance, modelled as a fixed amount of attention split over the deals, each deal's chance of being the winner falling in proportion: then n deals flop at least as often as one focused deal.",
    prop := moreDealsMoreFlops,
    verdict := .repaired attentionSplit moreDealsMoreFlops_refuted attentionSplit_holds,
    flaw := some .nonSequitur, minor := true,
    note := "A power law alone favors more independent draws, not fewer. The claim rests on the next-sentence premise that diversifying changes what you pick (deals that fit a portfolio instead of fund-returners), which is asserted rather than shown." },
  { id := "ch07.vc-power-law", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "Venture returns follow a power law, not a normal distribution: a small handful of companies radically outperform all the rest.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch07.ff-2005-fund", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "In Founders Fund's 2005 fund, Facebook returned more than all other investments combined, and Palantir is set to return more than all others except Facebook.",
    kind := .argument,
    reading := "With fb ≥ pal + rest and pal ≥ rest: Facebook is at least half the fund's return and the top two at least three quarters.",
    prop := ∀ fb pal rest : ℝ, 0 ≤ rest → pal + rest ≤ fb → rest ≤ pal →
      (fb + pal + rest) / 2 ≤ fb ∧ 3 / 4 * (fb + pal + rest) ≤ fb + pal,
    verdict := .proved fun _ _ _ _ h1 h2 => ⟨by linarith, by linarith⟩ },
  { id := "ch07.all-our-funds", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "This uneven pattern is not unusual; Founders Fund sees it in all its other funds too.",
    kind := .empirical, reading := "Recorded as given.",
    prop := True, verdict := .premise },
  { id := "ch07.biggest-secret", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "The biggest secret in venture capital: the best investment in a successful fund equals or beats the entire rest of the fund combined.",
    kind := .argument,
    reading := "Read as a consequence of a steep power law. It holds for any fund size when returns fall off like 1/k^2 by rank, or when each investment returns at least twice the next.",
    prop := topDominatesSteep,
    verdict := .proved steep_holds,
    note := "True under a steep law, not under any power law (see ch07.top-dominates-rest). The evidence offered is one firm's funds." },
  { id := "ch07.two-rules-implied", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "This implies two strange rules for venture capitalists.",
    kind := .argument,
    reading := "'Successful fund' read as one returning at least twice its size. If the best deal beats the rest combined, then in such a fund the best deal alone returns the whole fund. With success read as merely returning the fund, the best deal need return only half.",
    prop := (∀ best rest F : ℝ, rest ≤ best → 2 * F ≤ best + rest → F ≤ best) ∧
      (∀ best rest F : ℝ, rest ≤ best → F ≤ best + rest → F / 2 ≤ best),
    verdict := .proved ⟨fun _ _ _ h1 h2 => by linarith, fun _ _ _ h1 h2 => by linarith⟩ },
  { id := "ch07.rule1", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "Rule 1: only invest in companies that have the potential to return the value of the entire fund.",
    kind := .normative,
    reading := "Read for positions: with n equal positions in a fund of size F, a position with multiple m returns the fund exactly when m ≥ n. So Rule 1's demand grows with the number of positions.",
    prop := ∀ (F m : ℝ) (n : ℕ), 0 < F → 0 < n → (F ≤ F / n * m ↔ (n : ℝ) ≤ m),
    verdict := .proved rule1_iff },
  { id := "ch07.rule1-restrictive", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "Rule 1 is scary because it rules out most possible investments; even quite successful companies usually succeed on a humbler scale.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch07.rule2-self-reference", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "Rule 2: because Rule 1 is so restrictive, there can't be any other rules.",
    kind := .argument,
    reading := "Rule 2 read as a rule about selection rules: the rules for choosing investments hold only Rule 1, and Rule 2 sits one level up as a rule about that set. A model shows the reading is consistent. Read literally, with both rules in one set that Rule 2 says holds only Rule 1, it cannot hold (theorem rule2Literal_refuted); the book means that as a joke.",
    prop := rule2TwoLevels,
    verdict := .witnessed rule2TwoLevels_holds,
    note := "Rule 2 is a rule about selection rules: add no other filter to Rule 1. Read that way it is consistent, and the literal self-reference is a joke, not a flaw." },
  { id := "ch07.rule2-justification", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "Rule 1 is so restrictive that no other rule can be added.",
    kind := .argument,
    reading := "Rule 1 leaves k candidates that could return the fund. A second rule, unrelated to returning the fund, rejects each of them with chance r (0 < r < 1), independently, so it leaves none with chance r^k. That chance is larger the smaller k is: the more restrictive Rule 1, the more a second rule risks leaving nothing to invest in.",
    prop := ∀ (r : ℝ) (j k : ℕ), 0 < r → r < 1 → j < k → r ^ k < r ^ j,
    verdict := .proved fun r j k h0 h1 hjk => second_rule_costlier r j k h0 h1 hjk,
    note := "Shows why restrictiveness raises the cost of a second rule; 'can't be any other rules' turns that rising cost into a ban. A second rule that tracked fund-returning potential would cost less." },
  { id := "ch07.instagram-312x", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "Andreessen Horowitz put $250,000 into Instagram in 2010 and netted $78 million when Facebook bought it for $1 billion, a 312x return.",
    kind := .numeric,
    reading := "$78 million read as total proceeds: 78,000,000 / 250,000 = 312, the printed multiple. The stake this implies at the $1 billion sale is 78,000,000 / 1,000,000,000 = 7.8% (derived, not printed).",
    prop := (78000000 : ℚ) / 250000 = 312 ∧ (78000000 : ℚ) / 1000000000 = 78 / 1000,
    verdict := .computed (by norm_num) },
  { id := "ch07.instagram-timing", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "Facebook bought Instagram just two years later, a return in less than two years.",
    kind := .numeric,
    reading := "'Two years later' read by calendar year (2010 to 2012); 'less than two years' as elapsed time. Both hold if, say, the investment came in late 2010 and the sale in early 2012.",
    prop := ∃ t₀ t₁ : ℚ, 2010 ≤ t₀ ∧ t₀ < 2011 ∧ 2012 ≤ t₁ ∧ t₁ < 2013 ∧ t₁ - t₀ < 2,
    verdict := .witnessed ⟨2010 + 3 / 4, 2012 + 1 / 4, by norm_num⟩,
    note := "Reconciled by reading the two phrases at different precision." },
  { id := "ch07.instagram-19", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "With a $1.5 billion fund, if they only wrote $250,000 checks they would need 19 Instagrams just to break even.",
    kind := .numeric,
    reading := "Break even = proceeds at least $1.5 billion, in millions. 19 × 78 = 1,482 < 1,500, so 19 is not enough; 1,500 / 78 ≈ 19.2, so 20 are needed. (Also: 6,000 such checks would need 6,000x each to meet Rule 1, and 6,000 / 312 ≈ 19.2.)",
    prop := (1500 : ℚ) ≤ 19 * 78,
    verdict := .repaired ((19 : ℚ) < 1500 / 78 ∧ (1500 : ℚ) / 78 < 20 ∧ (1500 : ℚ) ≤ 20 * 78)
      (by norm_num) (by norm_num),
    flaw := some .numericError, minor := true,
    note := "19 × $78 million is $1,482 million, just short of $1.5 billion, so 20 are strictly needed. The point that small checks cannot return a large fund is unaffected." },
  { id := "ch07.instagram-whole-company", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "The Instagram case shows what happens when you break Rule 1.",
    kind := .argument,
    reading := "In millions: Instagram sold for $1,000 and the fund was $1,500. No stake up to 100% of a $1,000 sale returns a $1,500 fund.",
    prop := ∀ stake : ℝ, stake ≤ 1 → stake * 1000 < 1500,
    verdict := .proved fun _ h => by linarith,
    note := "At the price it actually sold for, Instagram could not have returned the fund at any check size. The example fits Rule 1 only if 'potential' means what Instagram might have become, not the $1 billion sale." },
  { id := "ch07.instagram-bigger-checks", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "This is why investors put much more money into any company worth funding.",
    kind := .argument,
    reading := "In millions, with the book's figures (a 1,500 fund, a 312x multiple): the number of Instagram-sized wins needed to return the fund, 1,500 / (312 × check), falls as the check grows. One win is enough once the check reaches 1,500 / 312 ≈ 4.8, about 19 times the 0.25 actually invested.",
    prop := ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → 1500 / (312 * c₂) < 1500 / (312 * c₁),
    verdict := .proved fun c₁ c₂ h0 h12 =>
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith) },
  { id := "ch07.a16z-conflicted", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "Andreessen Horowitz would have invested more in Instagram's later rounds had a previous investment not conflicted it out.",
    kind := .empirical,
    reading := "Recorded as given. The $1.5 billion fund size is also taken as given; we do not check which of the firm's funds made the 2010 investment.",
    prop := True, verdict := .premise },
  { id := "ch07.back-every-resource", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "Venture capitalists must find the few companies that will go from 0 to 1 and back them with every resource.",
    kind := .normative, reading := "Advice; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch07.portfolio-uncertainty", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "No one knows in advance which companies will succeed, so even the best firms hold a portfolio, but every company in it must be able to succeed at vast scale.",
    kind := .argument,
    reading := "Only the reconciliation of 'hold a portfolio' with Rule 1 is modelled: several equal positions, alike ex ante (each with the same potential multiple, at least the number of positions, so each could return the fund), with different outcomes ex post (one returns the fund, another returns almost nothing). That no one can know in advance which is which is taken as given, not shown.",
    prop := ∃ (n : ℕ) (pot real : Fin n → ℝ), 2 ≤ n ∧ (∀ i, (n : ℝ) ≤ pot i) ∧ (∀ i j, pot i = pot j) ∧
      (∀ i, real i ≤ pot i) ∧ ∃ i j, (n : ℝ) ≤ real i ∧ real j < 1,
    verdict := .witnessed ⟨6, fun _ => 10, fun i => if i = 0 then 10 else 0, by norm_num,
      fun _ => by norm_num, fun _ _ => rfl, fun i => by by_cases h : i = 0 <;> simp [h],
      0, 1, by norm_num, by simp⟩,
    note := "No conflict: Rule 1 limits what goes into the portfolio, not whether there is one." },
  { id := "ch07.ff-five-to-seven", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "Founders Fund focuses on five to seven companies per fund, each of which could become a multibillion-dollar business.",
    kind := .argument,
    reading := "With 5 to 7 equal positions, Rule 1 asks only for a 5x to 7x potential per position, so its bite comes from requiring very large companies, not from the multiple.",
    prop := ∀ n : ℕ, 5 ≤ n → n ≤ 7 → ∀ F m : ℝ, 0 < F → (F ≤ F / n * m ↔ (n : ℝ) ≤ m),
    verdict := .proved fun n h5 _ F m hF => rule1_iff F m n hF (by omega) },
  { id := "ch07.lottery-mindset", chapter := .ch 7, section_ := "The Power Law of Venture Capital",
    text := "Shifting from a business's substance to whether it fits a hedging strategy turns venture investing into buying lottery tickets, and prepares you to lose.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  -- Why People Don't See the Power Law
  { id := "ch07.clear-only-over-time", chapter := .ch 7, section_ := "Why People Don't See the Power Law",
    text := "The power law becomes clear only over time; early on, exponential and linear growth look alike.",
    kind := .argument,
    reading := "Compare (1 + g)^t with the straight line 1 + g·t. They agree at t = 0 and t = 1 and the exponential pulls ahead from t = 2 on.",
    prop := ∀ g : ℝ, ((1 + g) ^ 0 = 1 + g * 0 ∧ (1 + g) ^ 1 = 1 + g * 1) ∧
      (0 < g → ∀ t : ℕ, 2 ≤ t → 1 + g * t < (1 + g) ^ t),
    verdict := .proved fun g => ⟨by norm_num, fun hg t ht => exp_beats_linear g hg t ht⟩ },
  { id := "ch07.ten-year-split", chapter := .ch 7, section_ := "Why People Don't See the Power Law",
    text := "After 10 years a portfolio of 10 promising companies is split not into winners and losers but into one dominant investment and everything else.",
    kind := .argument,
    reading := "Exponential growth: the fastest grower eventually beats any multiple of the others. By year 10 the leader beats the other nine together only if it grows about 25% a year faster: 2x a year against 1.5x does it (9 × 1.5^10 < 2^10); 1.5x against 1.4x does not.",
    prop := (∀ a b K : ℝ, 0 < b → b < a → ∃ t : ℕ, K * b ^ t < a ^ t) ∧
      9 * (3 / 2 : ℝ) ^ 10 < 2 ^ 10 ∧ (3 / 2 : ℝ) ^ 10 < 9 * (7 / 5) ^ 10,
    verdict := .proved ⟨eventually_dominates, by norm_num, by norm_num⟩,
    note := "Eventual dominance is a theorem; the ten-year timing holds only if growth rates differ widely." },
  { id := "ch07.early-stage-average", chapter := .ch 7, section_ := "Why People Don't See the Power Law",
    text := "Investors spend most time on new, early-stage companies, most of which are by definition average, so they see differences of degree, not dominance versus failure.",
    kind := .empirical,
    reading := "Recorded as an assumption. 'Average' read as 'typical'.",
    prop := True, verdict := .premise,
    note := "Under a skewed distribution most companies are below the mean, so 'typical' is the sense that works." },
  { id := "ch07.problem-companies", chapter := .ch 7, section_ := "Why People Don't See the Power Law",
    text := "Since nobody wants to give up on an investment, VCs often spend more time on problem companies than on clear successes.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch07.hide-in-plain-sight", chapter := .ch 7, section_ := "Why People Don't See the Power Law",
    text := "Power law distributions are so big they hide in plain sight; outsiders picture venture capital as a small, quirky world like Shark Tank.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch07.vc-economy-ratios", chapter := .ch 7, section_ := "Why People Don't See the Power Law",
    text := "Under 1% of new U.S. businesses get venture funding and VC is under 0.2% of GDP, yet venture-backed companies create 11% of private-sector jobs.",
    kind := .numeric,
    reading := "Ratios implied by the bounds: revenue at 21% of GDP is more than 105 times the yearly VC investment; 11% of jobs is more than 11 times the share of new businesses funded.",
    prop := ∀ inv biz : ℚ, 0 < inv → inv < 2 / 10 → 0 < biz → biz < 1 → 105 < 21 / inv ∧ 11 < 11 / biz,
    verdict := .proved fun inv biz h1 h2 h3 h4 =>
      ⟨by rw [lt_div_iff₀ h1]; linarith, by rw [lt_div_iff₀ h3]; linarith⟩,
    note := "The ratios compare a yearly flow (new investment, new businesses) with the stock of all companies ever backed, so they overstate the return on any one year's investment." },
  { id := "ch07.vc-revenue-gdp", chapter := .ch 7, section_ := "Why People Don't See the Power Law",
    text := "Venture-backed companies generate annual revenues equal to an astounding 21% of GDP.",
    kind := .argument,
    reading := "The 21% figure is taken as given. The 'astounding' framing treats revenue over GDP as a share of the economy. Test of that yardstick: GDP is the sum of value added (revenue minus inputs bought from other firms), and shares of output add up to at most 100%; revenue shares need not. Two firms, one selling 50 of inputs to the other, which sells 100 to consumers, have revenues of 150 against a GDP of 100. What holds: a firm's value added is at most its revenue, so 21% is an upper bound on these companies' share of output.",
    prop := revenueSharesAddUp,
    verdict := .repaired (∀ rev inputs gdp : ℝ, 0 ≤ inputs → rev = 21 / 100 * gdp → rev - inputs ≤ 21 / 100 * gdp)
      revenueSharesAddUp_refuted (fun _ _ _ hi h => by linarith),
    flaw := some .unitMismatch, minor := true,
    note := "Comparing revenue to GDP is a common but loose yardstick, since revenue counts purchased inputs that GDP nets out, so 21% overstates these companies' share of output. The problem is the 'astounding' framing, not a false figure." },
  { id := "ch07.dozen-largest-tech", chapter := .ch 7, section_ := "Why People Don't See the Power Law",
    text := "The dozen largest tech companies were all venture-backed; together they are worth over $2 trillion, more than all other tech companies combined.",
    kind := .numeric,
    reading := "Recorded as given; the book prints no figure that can be recomputed. For scale only: over $2,000 billion among 12 companies is over $166 billion each on average.",
    prop := True, verdict := .premise },
  -- What to Do with the Power Law
  { id := "ch07.everybody-investor", chapter := .ch 7, section_ := "What to Do with the Power Law",
    text := "Everyone is an investor: a founder invests time in a startup, and choosing a career is a bet that the work will be valuable decades from now.",
    kind := .argument,
    reading := "'Investor' widened to anyone who allocates a scarce resource (time) to uncertain payoffs. Reconciled with 'life is not a portfolio': a person who allocates time, where each venture needs more than half of it, can run at most one.",
    prop := ∃ θ : ℝ, 1 / 2 < θ ∧ ∀ (n : ℕ) (t : Fin n → ℝ), ∑ i, t i ≤ 1 → (∀ i, θ ≤ t i) → n ≤ 1,
    verdict := .witnessed one_venture_at_a_time,
    note := "The analogy shifts 'investor' from capital to time, but the book marks the difference itself in the next paragraph: time, unlike money, cannot be spread thin." },
  { id := "ch07.folk-diversification", chapter := .ch 7, section_ := "What to Do with the Power Law",
    text := "The common answer is a diversified portfolio ('don't put all your eggs in one basket'); folk wisdom and finance treat spreading bets as strength.",
    kind := .empirical, reading := "A report of common belief; recorded as given.",
    prop := True, verdict := .premise },
  { id := "ch07.as-few-as-possible", chapter := .ch 7, section_ := "What to Do with the Power Law",
    text := "Investors who understand the power law make as few investments as possible.",
    kind := .argument,
    reading := "Under the attention premise of ch07.spray-and-pray (fixed attention a split over n deals), the chance of catching a winner with n deals is at most the chance with one.",
    prop := ∀ (a : ℝ) (n : ℕ), 0 < n → 0 ≤ a → a ≤ 1 → 1 - (1 - a / n) ^ n ≤ a,
    verdict := .proved fun a n hn h0 h1 => by
      have := attentionSplit_holds a n hn h0 h1
      linarith,
    note := "Valid only with that premise. With independent deals of fixed quality, more deals raise the chance of catching the outlier; see ch07.spray-and-pray." },
  { id := "ch07.cannot-diversify-life", chapter := .ch 7, section_ := "What to Do with the Power Law",
    text := "Life is not a portfolio: a founder cannot run dozens of companies at once, and no one can keep dozens of equally possible careers in reserve.",
    kind := .argument,
    reading := "Time shares sum to at most 1; if each venture or career needs at least θ of one's time to work, at most 1/θ can run at once (fewer than 24 whenever θ > 1/24).",
    prop := ∀ (n : ℕ) (θ : ℝ) (t : Fin n → ℝ), ∑ i, t i ≤ 1 → (∀ i, θ ≤ t i) → (n : ℝ) * θ ≤ 1,
    verdict := .proved time_budget },
  { id := "ch07.schools-homogenize", chapter := .ch 7, section_ := "What to Do with the Power Law",
    text := "Schools teach the opposite: every class period lasts 45 minutes, students move at the same pace, and college students hedge with many minor skills.",
    kind := .empirical,
    reading := "Recorded as an assumption; 'every' read as rhetoric about the typical school.",
    prop := True, verdict := .premise,
    note := "Taken literally the universal is false (block schedules exist); the point does not depend on it." },
  { id := "ch07.it-matters-what-you-do", chapter := .ch 7, section_ := "What to Do with the Power Law",
    text := "It is false that it doesn't matter what you do as long as you do it well; focus on something you are good at, but first ask whether it will be valuable.",
    kind := .argument,
    reading := "Payoff = skill × value of the field. If skill varies within a factor of 4 (1/2 to 2) and field value from 1 to 100, the weakest worker in the best field beats the strongest in the worst. The ranges are illustrative.",
    prop := ∀ s s' v v' : ℝ, 1 / 2 ≤ s → 0 ≤ s' → s' ≤ 2 → 100 ≤ v → 0 ≤ v' → v' ≤ 1 → s' * v' < s * v,
    verdict := .proved fun s s' v v' hs hs0 hs2 hv hv0 hv1 => by
      nlinarith [mul_nonneg (sub_nonneg.2 hs2) hv0, mul_nonneg (sub_nonneg.2 hs) (by linarith : (0 : ℝ) ≤ v),
        mul_nonneg hs0 (sub_nonneg.2 hv1)],
    note := "Follows only if field values spread far more than skill does; that is the power-law premise applied to careers." },
  { id := "ch07.dont-necessarily-start", chapter := .ch 7, section_ := "What to Do with the Power Law",
    text := "You should not necessarily start a company even if very talented; too many people start companies, and those who grasp the power law consider joining the best company while it grows fast.",
    kind := .normative, reading := "Advice; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch07.google-stake", chapter := .ch 7, section_ := "What to Do with the Power Law",
    text := "Owning 100% of a failed venture is 100% of nothing, while 0.01% of Google is worth more than $35 million.",
    kind := .numeric,
    reading := "In millions: 0.01% worth over $35 means Google is worth over $350,000 million ($350 billion). '100% of nothing' needs no check.",
    prop := ∀ G : ℚ, 35 < 1 / 10000 * G → 350000 < G,
    verdict := .proved fun G h => by linarith },
  { id := "ch07.companies-dwarf-roles", chapter := .ch 7, section_ := "What to Do with the Power Law",
    text := "Differences between companies dwarf differences in roles inside them.",
    kind := .argument,
    reading := "Payoff = stake × company value. Any stake, up to all of it, in a company worth under $35 million is worth less than 0.01% of a $350 billion company.",
    prop := ∀ stake V : ℝ, 0 ≤ stake → stake ≤ 1 → 0 ≤ V → V < 35 → stake * V < 1 / 10000 * 350000,
    verdict := .proved fun stake V h0 h1 hV h => by nlinarith },
  { id := "ch07.singular-things", chapter := .ch 7, section_ := "What to Do with the Power Law",
    text := "The most important things are singular: one market beats all others (Chapter 5), one distribution strategy dominates (Chapter 11), and some moments matter far more (Chapter 9).",
    kind := .empirical, reading := "Cross-references; recorded as assumptions checked in those chapters.",
    prop := True, verdict := .premise },
  { id := "ch07.think-where-on-curve", chapter := .ch 7, section_ := "What to Do with the Power Law",
    text := "A world that denies the power law will not frame your decisions for you; what matters most is rarely obvious, maybe secret, so think hard about where your actions fall on the curve.",
    kind := .normative, reading := "Advice; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch07.consistent", chapter := .ch 7, section_ := "What to Do with the Power Law",
    text := "The chapter's premises used by its arguments can all hold at once.",
    kind := .argument,
    reading := "One model: a fund of six equal positions (fund size 6) with realized returns 64 (Facebook-like), 16 (Palantir-like) and 5 for the rest; every position with a 10x potential (Rule 1 needs 6x); fixed attention split across deals; a person who needs more than half their time for one venture; Rule 2 as a rule about selection rules; and the Instagram multiple.",
    prop := consistentModel,
    verdict := .witnessed consistent_holds }
]

end ZeroToLean.Ch07
