import Mathlib
import ZeroToLean.Core

/-!
# Chapter 11: If You Build It, Will They Come?

Concepts: distribution, the nerd's distrust of sales, hidden salesmanship, "it sells itself",
customer lifetime value against customer acquisition cost, the distribution continuum (complex
sales, personal sales, the doldrums, marketing and advertising, viral marketing), the power law
of distribution, selling to non-customers, and "everybody sells".

Main findings:
* The deal-size figures work as typical points on a continuum, not as exhaustive bands.
* Warby Parker's CLV is computed as price times pairs, which is revenue, though the book defines
  CLV as net profit.
* "If you don't know any grandmasters, it is because their art is hidden" cannot be checked by
  any observation the reader can make.
* "Power law of distribution, so the kitchen sink fails" needs the further claim that a channel
  pays only once you nail it; with linear returns, spreading effort is worse but still works.
* The PayPal growth figures (7% a day, doubling in about 10 days, hundreds of thousands of users
  after four or five months from 24) check out to the stated precision.
-/

namespace ZeroToLean.Ch11

noncomputable section

/-! ## Nerds vs. salesmen -/

theorem industry_figures : (150 : ℚ) < 450 ∧ (450 : ℚ) / 150 = 3 := by norm_num

/-- A prospect's belief about the product, and the doctors already in the network. -/
structure Market where
  belief : ℝ
  doctors : ℕ

/-- Persuasion changes the prospect's belief. -/
def persuade (m : Market) : Market := { m with belief := m.belief + 1 }

/-- A completed sale adds a doctor to the network. -/
def closeSale (m : Market) : Market := { m with doctors := m.doctors + 1 }

/-- What the product is worth to consumers grows with the doctors in it. -/
def consumerValue (m : Market) : ℕ := m.doctors

theorem persuasion_vs_sale :
    (∀ m, consumerValue (persuade m) = consumerValue m) ∧
      (∀ m, consumerValue m < consumerValue (closeSale m)) :=
  ⟨fun _ => rfl, fun m => Nat.lt_succ_self m.doctors⟩

/-- Perceived difficulty is actual difficulty times visibility. Engineering is fully visible;
sales has visibility `vS < 1`. Then the perceived ratio (engineering over sales) exceeds the
true one. -/
theorem visibility_bias (dE dS vS : ℝ) (hE : 0 < dE) (hS : 0 < dS) (hv0 : 0 < vS) (hv1 : vS < 1) :
    dE / dS < dE / (dS * vS) :=
  div_lt_div_of_pos_left hE (mul_pos hS hv0) (mul_lt_of_lt_one_right hS hv1)

/-! ## Sales is hidden -/

/-- Chance of a hypothesis after an observation, by Bayes' rule. -/
def posterior (prior likeH likeNotH : ℝ) : ℝ :=
  prior * likeH / (prior * likeH + (1 - prior) * likeNotH)

theorem posterior_same (p l : ℝ) (hl : 0 < l) : posterior p l l = p := by
  unfold posterior
  rw [show p * l + (1 - p) * l = l by ring, mul_div_assoc, div_self hl.ne', mul_one]

/-- The falsifiability test: can the reader's observation (knowing no grandmasters) count
against "you have met one", that is, lower its probability for some prior? With the art hidden,
you know none whether or not you have met one (both likelihoods are 1). -/
def unseenCountsAgainst : Prop := ∃ p : ℝ, 0 < p ∧ p < 1 ∧ posterior p 1 1 < p

theorem unseen_never_against : ¬unseenCountsAgainst := by
  rintro ⟨p, _, _, h⟩
  rw [posterior_same _ _ one_pos] at h
  exact lt_irrefl _ h

/-- What does hold: the observation leaves the belief exactly where the prior put it. -/
def unseenRestsOnPrior : Prop := ∀ p : ℝ, posterior p 1 1 = p

theorem unseen_prior : unseenRestsOnPrior := fun p => posterior_same p 1 one_pos

/-- Customers won: reach (from distribution) times appeal (from the product). -/
def customers (reach appeal : ℝ) : ℝ := reach * appeal

theorem no_distribution_bad_business (a : ℝ) : customers 0 a = 0 := by simp [customers]

/-! ## How to sell a product -/

theorem distribution_asymmetry :
    (∀ a r1 r2 : ℝ, 0 < a → r1 < r2 → customers r1 a < customers r2 a) ∧
      ∀ a : ℝ, customers 0 a = 0 :=
  ⟨fun a _ _ ha h => by unfold customers; exact mul_lt_mul_of_pos_right h ha,
    no_distribution_bad_business⟩

/-- Profit from `n` customers, each worth `clv` over the relationship and costing `cac` to win,
less other costs `fixed`. -/
def profit (n clv cac fixed : ℝ) : ℝ := n * (clv - cac) - fixed

theorem clv_must_exceed_cac (n clv cac fixed : ℝ) (hn : 0 < n) (hf : 0 ≤ fixed)
    (h : 0 < profit n clv cac fixed) : cac < clv := by
  unfold profit at h
  by_contra hc
  rw [not_lt] at hc
  have : n * (clv - cac) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn.le (by linarith)
  linarith

/-- The most it is worth spending to win a customer: margin times price times purchases. -/
def maxCac (margin price purchases : ℝ) : ℝ := margin * price * purchases

theorem higher_price_more_spend (m n p1 p2 : ℝ) (hm : 0 < m) (hn : 0 < n) (h : p1 < p2) :
    maxCac m p1 n < maxCac m p2 n := by
  unfold maxCac
  have h1 : m * p1 < m * p2 := mul_lt_mul_of_pos_left h hm
  exact mul_lt_mul_of_pos_right h1 hn

inductive Method
  | viral
  | advertising
  | doldrums
  | personal
  | complex
  deriving DecidableEq, Repr

/-- One choice of boundaries: the printed figures are typical deal sizes on a continuum, and each
method covers the stretch up to the next. -/
def methodFor (x : ℝ) : Method :=
  if x < 10 then .viral
  else if x < 500 then .advertising
  else if x < 2000 then .doldrums
  else if x < 1000000 then .personal
  else .complex

/-- The book's examples land in their own bands: Warby Parker ($100 a pair), the convenience-store
software ($1,000), ZocDoc (a few thousand), personal sales ($10,000–$100,000), a deal in the
printed gap ($500,000), and Palantir ($1 million to $100 million). -/
def bandsAsTypicalPoints : Prop :=
  methodFor 100 = .advertising ∧ methodFor 1000 = .doldrums ∧ methodFor 3000 = .personal ∧
    methodFor 10000 = .personal ∧ methodFor 100000 = .personal ∧ methodFor 500000 = .personal ∧
    methodFor 1000000 = .complex ∧ methodFor 100000000 = .complex

theorem bands_as_points : bandsAsTypicalPoints := by
  unfold bandsAsTypicalPoints methodFor
  norm_num

/-! ## Complex and personal sales -/

theorem spacex_politics : (500000 : ℚ) / 50 = 10000 ∧ (3000 : ℚ) < 10000 := by norm_num

theorem decade_growth :
    (57 : ℝ) < (3 / 2) ^ 10 ∧ (3 / 2 : ℝ) ^ 10 < 58 ∧ (2 : ℝ) ^ 10 = 1024 ∧
      (3 / 2 : ℝ) ^ 5 < 10 ∧ 10 < (3 / 2 : ℝ) ^ 6 ∧ (2 : ℝ) ^ 3 < 10 ∧ 10 < (2 : ℝ) ^ 4 := by
  norm_num

theorem zocdoc_deal : ∀ m : ℝ, 200 ≤ m → m ≤ 500 → 2000 ≤ 12 * m ∧ 12 * m < 10000 :=
  fun _ h1 h2 => ⟨by linarith, by linarith⟩

/-- Consumers grow with doctors (`a` per doctor) and the network's pull on doctors grows with
consumers (`b` per consumer): each doctor added makes the network more attractive to the next. -/
theorem zocdoc_loop : ∀ a b n : ℝ, 0 < a → 0 < b → b * (a * n) < b * (a * (n + 1)) := by
  intro a b n ha hb
  have h := mul_pos hb ha
  calc b * (a * n) < b * (a * n) + b * a := by linarith
    _ = b * (a * (n + 1)) := by ring

/-! ## The doldrums and advertising -/

/-- A channel works at yearly value `value` per customer when winning a customer costs less. -/
def works (value cac : ℝ) : Prop := cac < value

/-- Costs of winning a customer by a sales visit, by niche advertising and by mass advertising
under which a $1,000-a-year product has no working channel, while a $10,000 deal and a $100
product each have one. -/
def deadZoneModel : Prop :=
  ∃ visit adNiche adMass : ℝ,
    ¬works 1000 visit ∧ ¬works 1000 adNiche ∧ works 10000 visit ∧ works 100 adMass

theorem dead_zone : deadZoneModel :=
  ⟨3000, 5000, 40, by unfold works; norm_num⟩

/-- Net lifetime value: pairs bought times net profit per pair. -/
def netClv (pairs price unitCost : ℝ) : ℝ := pairs * (price - unitCost)

/-- As stated: "a few pairs at around $100, so CLV is a few hundred dollars", with CLV defined as
net profit. Literally, net profit per pair must equal the price, which needs zero cost. -/
def warbyAsStated : Prop := ∀ c : ℝ, 0 < c → netClv 3 100 c = 3 * 100

theorem warby_refuted : ¬warbyAsStated := by
  intro h
  have := h 1 one_pos
  unfold netClv at this
  norm_num at this

/-- Repaired: the few hundred dollars is revenue. With a net margin `m` of at most a third, net
CLV is at most $100, so a customer is worth at most 'dozens of dollars' to acquire, as the book
says a few lines later. -/
def warbyRepaired : Prop := ∀ m : ℝ, 0 < m → m ≤ 1 / 3 → 3 * 100 * m ≤ 100 ∧ 3 * 100 * m < 3 * 100

theorem warby_fixed : warbyRepaired := by
  intro m h0 h1
  constructor <;> linarith

/-! ## Viral marketing -/

/-- Users in generation `n` of a referral loop: each user brings `k` new ones. -/
def users (u0 k : ℝ) (n : ℕ) : ℝ := u0 * k ^ n

theorem viral_explodes (u0 k B : ℝ) (hu : 0 < u0) (hk : 1 < k) : ∃ n, B < users u0 k n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / u0) hk
  refine ⟨n, ?_⟩
  unfold users
  rw [div_lt_iff₀ hu] at hn
  calc B < k ^ n * u0 := hn
    _ = u0 * k ^ n := mul_comm _ _

theorem viral_bounded (u0 k : ℝ) (hu : 0 ≤ u0) (hk0 : 0 ≤ k) (hk1 : k < 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, users u0 k i ≤ u0 / (1 - k) := by
  unfold users
  rw [← Finset.mul_sum, geom_sum_eq (ne_of_lt hk1)]
  have h1 : 0 < 1 - k := by linarith
  have hp : 0 ≤ k ^ N := pow_nonneg hk0 N
  have key : (k ^ N - 1) / (k - 1) ≤ 1 / (1 - k) := by
    rw [show (k ^ N - 1) / (k - 1) = (1 - k ^ N) / (1 - k) by
      rw [← neg_div_neg_eq]; ring_nf]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1)
  calc u0 * ((k ^ N - 1) / (k - 1)) ≤ u0 * (1 / (1 - k)) := mul_le_mul_of_nonneg_left key hu
    _ = u0 / (1 - k) := by ring

/-- The viral threshold: above 1 the user base passes any bound; below 1 the total over all
generations stays under `u0 / (1 - k)`. -/
def viralThreshold : Prop :=
  (∀ u0 k B : ℝ, 0 < u0 → 1 < k → ∃ n, B < users u0 k n) ∧
    ∀ u0 k : ℝ, 0 ≤ u0 → 0 ≤ k → k < 1 → ∀ N : ℕ, ∑ i ∈ Finset.range N, users u0 k i ≤ u0 / (1 - k)

theorem viral_threshold : viralThreshold :=
  ⟨viral_explodes, fun u0 k hu hk0 hk1 N => viral_bounded u0 k hu hk0 hk1 N⟩

/-- In a fixed stretch of time, shorter cycles mean more generations. -/
theorem shorter_cycles :
    ∀ (u0 k : ℝ) (n1 n2 : ℕ), 0 < u0 → 1 < k → n2 < n1 → users u0 k n2 < users u0 k n1 := by
  intro u0 k n1 n2 hu hk h
  unfold users
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hk h) hu

theorem paypal_growth :
    (196 / 100 : ℝ) < (107 / 100) ^ 10 ∧ (107 / 100 : ℝ) ^ 10 < 2 ∧
      24 * (107 / 100 : ℝ) ^ 120 < 100000 ∧ 100000 < 24 * (107 / 100 : ℝ) ^ 124 ∧
      200000 < 24 * (107 / 100 : ℝ) ^ 150 ∧ 24 * (107 / 100 : ℝ) ^ 150 < 1000000 := by
  norm_num

/-! ## The power law of distribution -/

/-- Three channels whose strengths fall off as a power law: 1, 1/4, 1/9. -/
def strength : Fin 3 → ℝ := ![1, 1 / 4, 1 / 9]

/-- Linear returns: each unit of effort in channel `i` brings `strength i`. -/
def linearReturn (s e : Fin 3 → ℝ) : ℝ := ∑ i, s i * e i

/-- Threshold returns: a channel yields nothing until effort in it reaches `T`. -/
def thresholdReturn (s e : Fin 3 → ℝ) (T : ℝ) : ℝ := ∑ i, if T ≤ e i then s i * e i else 0

/-- As stated: with power-law channel strengths, the kitchen sink (effort split evenly) does
not work. -/
def kitchenSinkFails : Prop := linearReturn strength (fun _ => 1 / 3) ≤ 0

theorem kitchen_sink_refuted : ¬kitchenSinkFails := by
  unfold kitchenSinkFails linearReturn
  norm_num [Fin.sum_univ_three, strength]

/-- Repaired: if a channel works only above a threshold of effort, splitting a budget of 1 three
ways leaves every channel below a threshold of 1/2 and yields nothing, while putting it all
into the strongest channel works. Under linear returns, focus still beats splitting. -/
def concentrationNeeded : Prop :=
  thresholdReturn strength (fun _ => 1 / 3) (1 / 2) = 0 ∧
    0 < thresholdReturn strength ![1, 0, 0] (1 / 2) ∧
    linearReturn strength (fun _ => 1 / 3) < linearReturn strength ![1, 0, 0]

theorem concentration_holds : concentrationNeeded := by
  unfold concentrationNeeded thresholdReturn linearReturn
  norm_num [Fin.sum_univ_three, strength]

/-! ## Selling to non-customers; everybody sells -/

inductive Audience
  | customers
  | employees
  | investors
  deriving DecidableEq, Repr

/-- A company with a viral product: it needs the press for recruits and investors, not for
customers. -/
def needsPress (a : Audience) : Prop := a ≠ .customers

theorem press_for_company_not_product :
    ¬needsPress .customers ∧ needsPress .employees ∧ needsPress .investors := by
  unfold needsPress
  decide

theorem everyone_an_actor : ∀ (P : Type) (salesman persuasionFirst : P → Prop) (author : P),
    (∀ x, salesman x → persuasionFirst x) → (∀ x, salesman x) → persuasionFirst author :=
  fun _ _ _ a h1 h2 => h1 a (h2 a)

/-! ## One model for the whole chapter -/

def ch11Model : Prop :=
  ∃ clv cac u0 k : ℝ, cac < clv ∧ 0 < u0 ∧ 1 < k ∧ (∃ n, 100000 < users u0 k n) ∧
    deadZoneModel ∧ (∀ a : ℝ, customers 0 a = 0) ∧ bandsAsTypicalPoints ∧
    concentrationNeeded ∧ ¬needsPress .customers ∧ needsPress .employees

theorem ch11_consistent : ch11Model :=
  ⟨100, 20, 24, 107 / 100, by norm_num, by norm_num, by norm_num,
    viral_explodes 24 (107 / 100) 100000 (by norm_num) (by norm_num),
    dead_zone, no_distribution_bad_business, bands_as_points, concentration_holds,
    press_for_company_not_product.1, press_for_company_not_product.2.1⟩

/-! ## The ledger -/

open ZeroToLean in
def ledger : List Claim := [
  { id := "ch11.sales-underrated", chapter := .ch 11, section_ := "If You Build It, Will They Come?",
    text := "Sales is everywhere, yet most people underrate it, and Silicon Valley underrates it more than most.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch11.b-ship", chapter := .ch 11, section_ := "If You Build It, Will They Come?",
    text := "In The Hitchhiker's Guide to the Galaxy, the thinkers and the workers trick the salespeople and consultants into leaving on the B Ship, which lands on Earth.",
    kind := .empirical, reading := "A story the book uses to illustrate a bias; recorded as given.",
    prop := True, verdict := .premise },
  { id := "ch11.distribution-def", chapter := .ch 11, section_ := "If You Build It, Will They Come?",
    text := "Distribution is a catchall term for everything it takes to sell a product.",
    kind := .definition, reading := "Recorded as a definition.",
    prop := True, verdict := .premise },
  { id := "ch11.field-of-dreams", chapter := .ch 11, section_ := "If You Build It, Will They Come?",
    text := "Customers will not come just because you build it; you have to make that happen, and it is harder than it looks.",
    kind := .argument,
    reading := "Recorded as an assumption: reach does not come from building the product. Granted that, a product nobody reaches sells nothing however well it converts, which is immediate, so the claim rests on the premise. A viral product counts as building reach into the product.",
    prop := True, verdict := .premise },
  { id := "ch11.industry-figures", chapter := .ch 11, section_ := "Nerds vs. Salesmen",
    text := "U.S. advertising takes in $150 billion a year and employs more than 600,000 people; the sales industry, at $450 billion a year, is even bigger, and 3.2 million Americans work in sales.",
    kind := .numeric,
    reading := "Checks 'even bigger': sales revenue against advertising revenue. The headcounts have nothing in the text to recompute against.",
    prop := (150 : ℚ) < 450 ∧ (450 : ℚ) / 150 = 3,
    verdict := .computed industry_figures,
    note := "Sales is three times advertising by revenue." },
  { id := "ch11.ads-work-on-you", chapter := .ch 11, section_ := "Nerds vs. Salesmen",
    text := "Advertising works on nerds and on you; it plants impressions that drive sales later, and anyone who cannot acknowledge its likely effect on himself is doubly deceived.",
    kind := .argument,
    reading := "Recorded as an assumption. 'Doubly deceived' means moved by the ad and wrong in denying it, so the conclusion is immediate once one grants the premise that the ad moved you. Without that premise, someone unmoved who denies being moved is not deceived at all.",
    prop := True, verdict := .premise,
    note := "The premise 'it works on you' does all the work. It cannot be checked by introspection, which the book itself says is unreliable here; it can be checked by controlled ad studies." },
  { id := "ch11.engineering-transparent", chapter := .ch 11, section_ := "Nerds vs. Salesmen",
    text := "Nerds are used to transparency: in engineering a solution works or fails, and others' work is easy to judge because surface appearances matter little.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch11.sales-changes-appearances", chapter := .ch 11, section_ := "Nerds vs. Salesmen",
    text := "Sales is the opposite of engineering: a campaign to change surface appearances without changing the underlying reality.",
    kind := .definition,
    reading := "This seems to clash with ZocDoc later, where selling to doctors makes the product more valuable. Read the definition as describing the persuasion step (it changes beliefs, not the product), and ZocDoc's gain as coming from the completed sale (a doctor joins the network). A model is exhibited in which persuasion leaves the product's value unchanged and a completed sale raises it.",
    prop := (∀ m, consumerValue (persuade m) = consumerValue m) ∧
      (∀ m, consumerValue m < consumerValue (closeSale m)),
    verdict := .witnessed persuasion_vs_sale,
    note := "Reconciled: persuasion leaves the product as it was, and the sale it leads to can still improve a network product. The book also presents this definition as how sales looks to engineers." },
  { id := "ch11.sales-looks-easy", chapter := .ch 11, section_ := "Nerds vs. Salesmen",
    text := "People overrate the relative difficulty of science and engineering because those challenges are obvious; it takes hard work to make sales look easy.",
    kind := .argument,
    reading := "Perceived difficulty is actual difficulty times visibility. Engineering is fully visible; sales has visibility below 1. Then perceived engineering-to-sales difficulty exceeds the true ratio.",
    prop := ∀ dE dS vS : ℝ, 0 < dE → 0 < dS → 0 < vS → vS < 1 → dE / dS < dE / (dS * vS),
    verdict := .proved visibility_bias },
  { id := "ch11.salesmen-are-actors", chapter := .ch 11, section_ := "Sales Is Hidden",
    text := "All salesmen are actors whose priority is persuasion, not sincerity; we react badly only to the awkward, obvious ones, the bad salesmen.",
    kind := .definition, reading := "Recorded as an assumption; used in ch11.everyone-an-actor.",
    prop := True, verdict := .premise },
  { id := "ch11.sales-ladder", chapter := .ch 11, section_ := "Sales Is Hidden",
    text := "Sales ability ranges from novice to expert to master to grandmaster. Tom Sawyer getting friends to paint his fence was masterful; getting them to pay him for it was a grandmaster's move.",
    kind := .framework,
    reading := "Recorded as a framework: an ordered ladder from novice to grandmaster. Tom Sawyer's second move beats the first because being paid comes on top of avoiding the work, which is immediate.",
    prop := True, verdict := .premise },
  { id := "ch11.grandmasters-hidden", chapter := .ch 11, section_ := "Sales Is Hidden",
    text := "If you don't know any sales grandmasters, it is not because you have not met them but because their art is hidden in plain sight.",
    kind := .argument,
    reading := "Hypothesis H: you have met a grandmaster. Observation O: you know none. With the art hidden, O happens whether or not H holds, so both likelihoods are 1. The book does not say O supports H (reading it that way would be a strawman); it says O does not count against H. Tested: can O count against H, that is, lower its probability for some prior strictly between 0 and 1?",
    prop := unseenCountsAgainst,
    verdict := .repaired unseenRestsOnPrior unseen_never_against unseen_prior,
    flaw := some .unfalsifiable, minor := true,
    note := "Not knowing any grandmasters is predicted whether or not one has met them, so the reader's experience cannot count against the claim. Its support has to come from elsewhere, which the chapter gives only as anecdote (Tom Sawyer, disguised job titles, Musk)." },
  { id := "ch11.disguised-job-titles", chapter := .ch 11, section_ := "Sales Is Hidden",
    text := "Like acting, sales works best hidden, so nearly everyone in distribution has a job title that hides it: account executives, business development, investment bankers, politicians.",
    kind := .empirical,
    reading := "Recorded as an observation. It sits with the earlier count of 3.2 million Americans in sales if that count is by what people do rather than by job title; the book gives no split between the two.",
    prop := True, verdict := .premise },
  { id := "ch11.superstars-sell", chapter := .ch 11, section_ := "Sales Is Hidden",
    text := "In every career, sales ability separates superstars from also-rans: Wall Street dealmakers, law-firm rainmakers, self-promoting professors; even physics and cancer research follow persuasion.",
    kind := .empirical, reading := "A universal claim illustrated by four fields; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch11.hidden-everywhere", chapter := .ch 11, section_ := "Sales Is Hidden",
    text := "Even businesspeople underrate sales mainly because of a systematic effort to hide it at every level of every field, in a world secretly driven by it.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "Shares the structure of ch11.grandmasters-hidden: seeing little sales is what the claim predicts, so seeing little cannot count against it." },
  { id := "ch11.sells-itself", chapter := .ch 11, section_ := "Sales Is Hidden",
    text := "Anyone who says a real product 'sells itself' must be lying: either deluded (lying to himself) or selling something, and so contradicting himself.",
    kind := .argument,
    reading := "Recorded as an assumption. It rests on the chapter's premise that no real product sells itself: granted that, whoever says otherwise either believes a falsehood (deluded) or does not believe what he says, which is immediate.",
    prop := True, verdict := .premise,
    note := "The dilemma adds no support for the premise: the 'deluded' horn assumes it. The 'selling' horn alone refutes nothing, since one can push a product that would also sell with no effort." },
  { id := "ch11.path-dependence", chapter := .ch 11, section_ := "Sales Is Hidden",
    text := "The best product does not always win; economists call it path dependence, but today's operating systems and keyboard layouts were not imposed by mere chance.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch11.bad-business-without-distribution", chapter := .ch 11, section_ := "Sales Is Hidden",
    text := "Distribution is part of the product's design: if you invent something new but no effective way to sell it, you have a bad business, however good the product.",
    kind := .argument,
    reading := "Recorded as an assumption. In a model where customers are reach times appeal, zero reach gives zero customers at every level of appeal; that follows from the model's own choice, so the claim rests on it.",
    prop := True, verdict := .premise },
  { id := "ch11.sales-alone-can-win", chapter := .ch 11, section_ := "How to Sell a Product",
    text := "Superior sales and distribution alone can create a monopoly even with no product differentiation; the converse is false, since even the strongest product needs a distribution plan.",
    kind := .argument,
    reading := "Customers are reach times appeal. With equal appeal, more reach wins more customers; with no reach, no appeal wins any.",
    prop := (∀ a r1 r2 : ℝ, 0 < a → r1 < r2 → customers r1 a < customers r2 a) ∧ ∀ a : ℝ, customers 0 a = 0,
    verdict := .proved distribution_asymmetry,
    note := "Valid under the model. 'Monopoly' is read as winning the larger share; the model says nothing about how lasting the lead is. The model treats reach and appeal alike, so the asymmetry itself rests on the book's premise that a product does not spread without a channel." },
  { id := "ch11.clv-exceeds-cac", chapter := .ch 11, section_ := "How to Sell a Product",
    text := "Two metrics limit distribution: customer lifetime value (CLV, average net profit over the relationship) must exceed customer acquisition cost (CAC).",
    kind := .argument,
    reading := "Profit from n customers is n(CLV - CAC) minus other costs F ≥ 0. Positive profit forces CAC < CLV.",
    prop := ∀ n clv cac fixed : ℝ, 0 < n → 0 ≤ fixed → 0 < profit n clv cac fixed → cac < clv,
    verdict := .proved clv_must_exceed_cac,
    note := "Valid; CLV > CAC is necessary, not sufficient, since other costs must also be covered." },
  { id := "ch11.price-and-spend", chapter := .ch 11, section_ := "How to Sell a Product",
    text := "The higher the price of your product, the more you have to spend to make a sale, and the more it makes sense to spend.",
    kind := .argument,
    reading := "The most worth spending to win a customer is margin times price times purchases, which rises with price.",
    prop := ∀ m n p1 p2 : ℝ, 0 < m → 0 < n → p1 < p2 → maxCac m p1 n < maxCac m p2 n,
    verdict := .proved higher_price_more_spend },
  { id := "ch11.continuum-bands", chapter := .ch 11, section_ := "How to Sell a Product",
    text := "Distribution methods lie on a continuum by deal size: complex sales (seven figures and up), personal sales ($10,000 to $100,000), a dead zone around $1,000, marketing and advertising (around $100), viral marketing.",
    kind := .framework,
    reading := "The printed figures read as typical deal sizes on a continuum ('might range' suggests this), each method covering the stretch up to the next. One choice of boundaries is exhibited under which every example lands in its own band: Warby Parker ($100), the convenience-store software ($1,000), ZocDoc (a few thousand), personal sales ($10,000–$100,000), a deal between the printed figures ($500,000) and Palantir ($1 million to $100 million).",
    prop := bandsAsTypicalPoints,
    verdict := .witnessed bands_as_points,
    note := "The figures are typical deal sizes on a continuum, not exhaustive bands. ZocDoc, at a few thousand dollars, sits at the low end of personal sales and is presented as a special case." },
  { id := "ch11.complex-sales", chapter := .ch 11, section_ := "Complex Sales",
    text := "With average sales of seven figures or more, every deal needs close personal attention: months of relationship-building, perhaps one sale every year or two, and service long after.",
    kind := .definition, reading := "Recorded as a definition of the method.",
    prop := True, verdict := .premise,
    note := "'A sale every year or two' here and 'just a few deals each year' for SpaceX differ, but both fit a range of rates; read as the slow end and the fast end of complex sales." },
  { id := "ch11.spacex-politics", chapter := .ch 11, section_ := "Complex Sales",
    text := "Elon Musk persuaded NASA to sign billion-dollar contracts although SpaceX employs over 3,000 people, mostly in California, while traditional aerospace employs over 500,000 across all 50 states.",
    kind := .numeric,
    reading := "Derived check of the political point: incumbent jobs per state against SpaceX's total. The 'more than' figures are used as approximate values.",
    prop := (500000 : ℚ) / 50 = 10000 ∧ (3000 : ℚ) < 10000,
    verdict := .computed spacex_politics,
    note := "On average each state has about 10,000 incumbent aerospace jobs, more than three times SpaceX's whole workforce, which is why Congress resists." },
  { id := "ch11.palantir-ceo-sells", chapter := .ch 11, section_ := "Complex Sales",
    text := "Complex sales works best without 'salesmen': Palantir has none, its CEO spends 25 days a month on the road, and its deals range from $1 million to $100 million.",
    kind := .numeric,
    reading := "Printed figures with nothing to recompute: Palantir's range starts at $1 million, the bottom of the complex-sales band ('seven figures or more'), and 25 travel days fit in any month.",
    prop := True, verdict := .premise },
  { id := "ch11.complex-growth", chapter := .ch 11, section_ := "Complex Sales",
    text := "Complex-sales businesses succeed with 50% to 100% growth a year over a decade, which seems slow next to viral growth; a 10x jump as soon as customers learn of a better product almost never happens.",
    kind := .numeric,
    reading := "Ten years at 50% gives 1.5^10; at 100%, 2^10. Also how long 10x takes at each rate.",
    prop := (57 : ℝ) < (3 / 2) ^ 10 ∧ (3 / 2 : ℝ) ^ 10 < 58 ∧ (2 : ℝ) ^ 10 = 1024 ∧
      (3 / 2 : ℝ) ^ 5 < 10 ∧ 10 < (3 / 2 : ℝ) ^ 6 ∧ (2 : ℝ) ^ 3 < 10 ∧ 10 < (2 : ℝ) ^ 4,
    verdict := .computed decade_growth,
    note := "The 'slow' path is still a 58x to 1,024x decade. A 10x rise takes about six years at 50% and about four at 100%." },
  { id := "ch11.start-small", chapter := .ch 11, section_ := "Complex Sales",
    text := "Good enterprise sales starts small; once reference customers use the product well, you can work toward ever bigger deals.",
    kind := .normative, reading := "Recorded as advice.",
    prop := True, verdict := .premise },
  { id := "ch11.personal-sales", chapter := .ch 11, section_ := "Personal Sales",
    text := "Most sales are not complex: deals of roughly $10,000 to $100,000, where the CEO need not do all the selling and the task is building a process for a modest sales team to reach a wide audience.",
    kind := .definition, reading := "Recorded as a definition of the method.",
    prop := True, verdict := .premise },
  { id := "ch11.box-bottom-up", chapter := .ch 11, section_ := "Personal Sales",
    text := "Box sold first to small groups with acute file-sharing problems, such as the Stanford Sleep Clinic, and grew to all of Stanford; selling the university president an enterprise-wide solution first would have sold nothing.",
    kind := .argument,
    reading := "Recorded as an assumption. The book's premise: in 2008 people did not know they needed cloud storage. With the unstated rule that no one buys what they do not know they need, a top-down sale fails at once, so the rule carries the claim.",
    prop := True, verdict := .premise,
    note := "The further claims (a forgotten failure under complex sales, a multibillion-dollar business under personal sales) are counterfactual history and cannot be checked." },
  { id := "ch11.zocdoc-deal-size", chapter := .ch 11, section_ := "Personal Sales",
    text := "ZocDoc charges doctors a few hundred dollars a month, an average deal of a few thousand dollars.",
    kind := .numeric,
    reading := "'A few hundred a month' read as $200–$500; 'a few thousand' as $2,000–$9,999. Twelve months of the first should land in the second.",
    prop := ∀ m : ℝ, 200 ≤ m → m ≤ 500 → 2000 ≤ 12 * m ∧ 12 * m < 10000,
    verdict := .computed zocdoc_deal },
  { id := "ch11.zocdoc-network", chapter := .ch 11, section_ := "Personal Sales",
    text := "Sometimes the product is a kind of distribution: each doctor ZocDoc's salespeople add makes the service more valuable to consumers, and more consumers make it more appealing to doctors.",
    kind := .argument,
    reading := "Consumers grow by a > 0 per doctor; the pull on doctors grows by b > 0 per consumer. Adding a doctor raises the pull on the next doctor.",
    prop := ∀ a b n : ℝ, 0 < a → 0 < b → b * (a * n) < b * (a * (n + 1)),
    verdict := .proved zocdoc_loop },
  { id := "ch11.doldrums", chapter := .ch 11, section_ := "Distribution Doldrums",
    text := "Between personal sales and traditional advertising lies a dead zone: inventory software for convenience stores at about $1,000 a year is too cheap to send a salesperson and too niche to advertise.",
    kind := .argument,
    reading := "A channel works when winning a customer costs less than the customer is worth a year. A model is exhibited with a sales visit at $3,000, niche advertising at $5,000 per customer and mass advertising at $40 per customer (illustrations, not figures from the book): a $1,000 product then has no working channel, while a $10,000 deal and a $100 product each have one.",
    prop := deadZoneModel,
    verdict := .witnessed dead_zone,
    note := "The dead zone is coherent: a price below both the visit cost and the niche-ad cost leaves no channel. Whether real costs fall that way is the book's empirical claim." },
  { id := "ch11.smb-bottleneck", chapter := .ch 11, section_ := "Distribution Doldrums",
    text := "Many small businesses lack tools big firms take for granted not because owners are backward or tools are missing, but because distribution is the hidden bottleneck.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch11.pg-detergent", chapter := .ch 11, section_ := "Marketing and Advertising",
    text := "Procter & Gamble cannot pay salespeople to sell detergent door to door, but does employ them for grocery chains, where one sale may mean 100,000 bottles.",
    kind := .argument,
    reading := "Recorded as an assumption: a sales call costs more than the margin on one bottle and less than the margin on 100,000 bottles. Granted that, the call does not pay at the door and does pay at the grocery chain, which only restates the two comparisons.",
    prop := True, verdict := .premise },
  { id := "ch11.warby-clv", chapter := .ch 11, section_ := "Marketing and Advertising",
    text := "Warby Parker glasses start around $100 a pair; if a customer buys a few pairs, CLV is a few hundred dollars, too little for personal selling, so it advertises, able to spend only dozens of dollars per new customer.",
    kind := .numeric,
    reading := "The book defined CLV as net profit. Literal: 'a few pairs at $100, so a few hundred dollars' makes net profit per pair equal the price, so any positive unit cost breaks it.",
    prop := warbyAsStated,
    verdict := .repaired warbyRepaired warby_refuted warby_fixed,
    flaw := some .unitMismatch,
    note := "Price times pairs is revenue, not net profit. Read as revenue, a net margin of a third or less brings CLV to $100 or under, which fits the book's own 'dozens of dollars' per customer. An alternative charitable reading keeps CLV at a few hundred and treats 'dozens' as a cautious target, but the CLV figure is still revenue." },
  { id := "ch11.ads-last-resort", chapter := .ch 11, section_ := "Marketing and Advertising",
    text := "Advertising works for low-priced, mass-appeal products without a viral loop, and for startups only when CAC and CLV rule out every other channel.",
    kind := .normative, reading := "Recorded as advice.",
    prop := True, verdict := .premise },
  { id := "ch11.ad-budgets", chapter := .ch 11, section_ := "Marketing and Advertising",
    text := "Startups should not try to outdo big companies' ad campaigns. PayPal's Scotty event flopped; Priceline's Captain Kirk ads worked, but Priceline was a major player by then. No early-stage startup can match big advertising budgets.",
    kind := .argument,
    reading := "Recorded as an assumption: ad impact rises with budget, and a startup's budget is smaller than a big company's. Its impact is then smaller, which is immediate.",
    prop := True, verdict := .premise,
    note := "The anecdote offers two explanations for the flop (the nerds picked the wrong actor; startups lack budgets); only the second supports the advice." },
  { id := "ch11.viral-def", chapter := .ch 11, section_ := "Viral Marketing",
    text := "A product is viral if its core function leads users to invite friends, as with Facebook and PayPal; the ideal viral loop is quick and frictionless.",
    kind := .definition,
    reading := "Recorded as a definition. Modeled in this file as a referral loop in which each generation of users is k times the one before.",
    prop := True, verdict := .premise },
  { id := "ch11.viral-threshold", chapter := .ch 11, section_ := "Viral Marketing",
    text := "If every new user leads to more than one additional user, you get a chain reaction of exponential growth.",
    kind := .argument,
    reading := "With k > 1 the user count passes any bound. With k < 1 the total over all generations stays under u0 / (1 - k).",
    prop := viralThreshold,
    verdict := .proved viral_threshold,
    note := "Correct: 1 is the threshold. At exactly 1 the total grows linearly; below 1 it is capped by the geometric sum." },
  { id := "ch11.cycle-time", chapter := .ch 11, section_ := "Viral Marketing",
    text := "Short cycle times make viral spread fast: a kitten video is forwarded within seconds and gets millions of views.",
    kind := .argument,
    reading := "In a fixed stretch of time, a shorter cycle means more generations n1 > n2, so more users when k > 1.",
    prop := ∀ (u0 k : ℝ) (n1 n2 : ℕ), 0 < u0 → 1 < k → n2 < n1 → users u0 k n2 < users u0 k n1,
    verdict := .proved shorter_cycles },
  { id := "ch11.paypal-growth", chapter := .ch 11, section_ := "Viral Marketing",
    text := "PayPal started with 24 users, all employees, and by paying people to sign up and refer friends grew 7% a day, nearly doubling every 10 days, reaching hundreds of thousands of users after four or five months.",
    kind := .numeric,
    reading := "Daily compounding at 7% from 24 users, with 30-day months. Checks 1.07^10 and the user count at 120, 124 and 150 days.",
    prop := (196 / 100 : ℝ) < (107 / 100) ^ 10 ∧ (107 / 100 : ℝ) ^ 10 < 2 ∧
      24 * (107 / 100 : ℝ) ^ 120 < 100000 ∧ 100000 < 24 * (107 / 100 : ℝ) ^ 124 ∧
      200000 < 24 * (107 / 100 : ℝ) ^ 150 ∧ 24 * (107 / 100 : ℝ) ^ 150 < 1000000,
    verdict := .computed paypal_growth,
    note := "Agrees. 1.07^10 is about 1.97 ('nearly doubled'). From 24 users, the count passes 100,000 on day 124 (just over four months) and is about 613,000 at five months. At exactly four months it is about 81,000." },
  { id := "ch11.paypal-fees-exceed-cac", chapter := .ch 11, section_ := "Viral Marketing",
    text := "The referral program cost $20 per customer, and the small fees on money transfers came to greatly exceed that acquisition cost.",
    kind := .empirical,
    reading := "Recorded as an assumption; it is an instance of CLV > CAC (ch11.clv-exceeds-cac).",
    prop := True, verdict := .premise },
  { id := "ch11.dominate-segment", chapter := .ch 11, section_ := "Viral Marketing",
    text := "Whoever first dominates the most important segment of a market with viral potential will be the last mover in the whole market.",
    kind := .empirical, reading := "A general claim; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch11.powersellers", chapter := .ch 11, section_ := "Viral Marketing",
    text := "Millions of emigrants wiring money home transacted too rarely; PayPal chose eBay's 20,000 PowerSellers, most with several auctions ending each day and buying almost as much as they sold.",
    kind := .numeric,
    reading := "Printed figure (20,000 PowerSellers) with nothing in the text to recompute it against: the book gives no count or payment rate for the emigrants.",
    prop := True, verdict := .premise,
    note := "The book's case rests on how often each user pays, not on how many users there are." },
  { id := "ch11.one-channel", chapter := .ch 11, section_ := "The Power Law of Distribution",
    text := "Distribution follows a power law: one channel is likely far stronger than all others, so the kitchen-sink approach (a few salespeople, some ads, viral features added late) does not work.",
    kind := .argument,
    reading := "Three channels with power-law strengths 1, 1/4, 1/9. As stated: under these strengths, splitting effort evenly does not work. Returns are linear unless stated. Repair: add the book's separate claim that a channel pays only once you nail it, modeled as a threshold of effort.",
    prop := kitchenSinkFails,
    verdict := .repaired concentrationNeeded kitchen_sink_refuted concentration_holds,
    flaw := some .nonSequitur, minor := true,
    note := "A power law in channel strength alone makes an even split worse, not useless. 'Doesn't work' rests on the book's separate claim that a channel pays only once you nail it, which is asserted rather than argued." },
  { id := "ch11.failure-cause", chapter := .ch 11, section_ := "The Power Law of Distribution",
    text := "Most businesses get no distribution channel to work, and poor sales rather than a bad product is the most common cause of failure; one working channel makes a great business.",
    kind := .empirical, reading := "Recorded as an assumption; no data is given.",
    prop := True, verdict := .premise },
  { id := "ch11.sell-the-company", chapter := .ch 11, section_ := "Selling to Non-Customers",
    text := "You must also sell your company to employees and investors; 'people will clamor to join' and 'investors will bang down our door' are versions of the sells-itself lie.",
    kind := .normative, reading := "Recorded as advice.",
    prop := True, verdict := .premise },
  { id := "ch11.media", chapter := .ch 11, section_ := "Selling to Non-Customers",
    text := "Selling your company to the media is a necessary part of selling it to everyone else; even a viral product that needs no press for customers needs it for investors and employees.",
    kind := .argument,
    reading := "'Necessary for selling to everyone else' and 'not needed for customers' would clash if both were about the product. Read the first as about selling the company, the second as about selling the product. A model is exhibited in which a viral company needs press for recruits and investors and not for customers.",
    prop := ∃ needs : Audience → Prop, ¬needs .customers ∧ needs .employees ∧ needs .investors,
    verdict := .witnessed ⟨needsPress, press_for_company_not_product⟩,
    note := "Reconciled: the two statements can hold together once each has its own audience." },
  { id := "ch11.everybody-sells", chapter := .ch 11, section_ := "Everybody Sells",
    text := "Everybody has something to sell, whether employee, founder or investor, even in a company of one; if you see no salespeople, you are the salesperson.",
    kind := .argument,
    reading := "Recorded as an assumption. It rests on the chapter's premise that someone in every company must sell (no product sells itself); granted that, if no one else sells, you do, which is immediate.",
    prop := True, verdict := .premise },
  { id := "ch11.everyone-an-actor", chapter := .ch 11, section_ := "Everybody Sells",
    text := "Combining 'all salesmen are actors whose priority is persuasion, not sincerity' with 'everybody sells' makes everyone, the author included, persuasion-first.",
    kind := .argument,
    reading := "Both statements taken in one sense of 'salesman'. The conclusion follows for any person, including the author.",
    prop := ∀ (P : Type) (salesman persuasionFirst : P → Prop) (author : P),
      (∀ x, salesman x → persuasionFirst x) → (∀ x, salesman x) → persuasionFirst author,
    verdict := .proved everyone_an_actor,
    note := "Valid, and it applies to the book itself. It does not make the book's claims false, since persuaders can say true things, but it removes the author's sincerity as a reason to accept them. Read with two senses of 'salesman' (a job, and having something to sell), the consequence disappears." },
  { id := "ch11.consistent", chapter := .ch 11, section_ := "If You Build It, Will They Come?",
    text := "The premises the chapter's arguments use hold together in one model.",
    kind := .framework,
    reading := "One model is exhibited: CLV $100 against CAC $20; a referral loop from 24 users at 7% per step passing 100,000; sales-visit and ad costs that make a dead zone at $1,000; reach-times-appeal sales; the continuum figures read as typical points; threshold returns per channel; a viral company that needs press only for recruits and investors.",
    prop := ch11Model,
    verdict := .witnessed ch11_consistent }
]

end

end ZeroToLean.Ch11
