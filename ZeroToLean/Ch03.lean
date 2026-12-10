import Mathlib
import ZeroToLean.Core

/-!
# Chapter 3: All Happy Companies Are Different

Concepts: creating value against capturing it; perfect competition and monopoly as the two
textbook models; free entry and zero long-run profit; Thiel's own sense of "monopoly" (no close
substitute); the lies about market definition (a union for monopolists, an intersection for
everyone else); why competition leaves no slack; static against dynamic monopoly; and the
inversion of Tolstoy.
-/

namespace ZeroToLean.Ch03

noncomputable section

/-! ## Creating value and capturing it -/

/-- A business seen two ways: the value it creates and the part of that value it keeps. -/
structure Business where
  created : ℝ
  captured : ℝ

/-- Creating more does not mean capturing more. -/
theorem create_not_capture :
    ∃ x y : Business, y.created < x.created ∧ x.captured < y.captured :=
  ⟨⟨200, 1 / 3⟩, ⟨100, 21 / 2⟩, by norm_num, by norm_num⟩

/-! ## The 2012 figures: U.S. airlines against Google

Money in billions of dollars, except the fare and the profit per trip, which are in dollars. -/

def fare : ℚ := 178
def profitPerTrip : ℚ := 37 / 100
def airlineRevenue : ℚ := 160
def googleRevenue : ℚ := 50
def googleMargin : ℚ := 21 / 100

/-- The airline margin implied by the per-trip figures, taking revenue per trip to be the fare. -/
def airlineMargin : ℚ := profitPerTrip / fare
def googleProfit : ℚ := googleRevenue * googleMargin
/-- Airline industry profit implied by revenue and the per-trip margin. -/
def airlineProfit : ℚ := airlineRevenue * airlineMargin
/-- One-way trips implied by revenue and the average fare. -/
def impliedTrips : ℚ := airlineRevenue * 10 ^ 9 / fare

theorem airline_margin_fig : 2 / 1000 < airlineMargin ∧ airlineMargin < 21 / 10000 := by
  norm_num [airlineMargin, profitPerTrip, fare]

theorem google_profit_fig : googleProfit = 21 / 2 := by
  norm_num [googleProfit, googleRevenue, googleMargin]

theorem hundred_times_fig :
    100 * airlineMargin < googleMargin ∧ googleMargin < 102 * airlineMargin := by
  norm_num [airlineMargin, profitPerTrip, fare, googleMargin]

theorem captures_more_fig :
    30 * airlineProfit < googleProfit ∧ googleProfit < 32 * airlineProfit := by
  norm_num [airlineProfit, airlineRevenue, airlineMargin, profitPerTrip, fare, googleProfit,
    googleRevenue, googleMargin]

theorem big_but_bad_fig :
    8 * 10 ^ 8 < impliedTrips ∧ impliedTrips < 9 * 10 ^ 8 ∧
      33 / 100 < airlineProfit ∧ airlineProfit < 34 / 100 := by
  norm_num [airlineRevenue, airlineProfit, airlineMargin, profitPerTrip, fare, impliedTrips]

/-! ## Perfect competition -/

/-- Homogeneous goods: buyers take the cheapest offer. A seller facing a rival price `r` sells
the whole demand `D` if it matches or beats `r`, and nothing otherwise. -/
def demandFor (D p r : ℝ) : ℝ := if p ≤ r then D else 0

theorem price_taker (D p r : ℝ) (h : r < p) : demandFor D p r = 0 := by
  unfold demandFor; simp [not_le.mpr h]

/-- Supply meets demand: a continuous supply curve that starts at or below demand and ends at or
above it crosses it. -/
theorem supply_meets_demand (S D : ℝ → ℝ) (lo hi : ℝ) (hle : lo ≤ hi)
    (hS : ContinuousOn S (Set.Icc lo hi)) (hD : ContinuousOn D (Set.Icc lo hi))
    (hlo : S lo ≤ D lo) (hhi : D hi ≤ S hi) : ∃ p ∈ Set.Icc lo hi, S p = D p := by
  have hc : ContinuousOn (fun p => S p - D p) (Set.Icc lo hi) := hS.sub hD
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun p => S p - D p) lo) ((fun p => S p - D p) hi) :=
    Set.mem_Icc.mpr ⟨by show S lo - D lo ≤ 0; linarith, by show 0 ≤ S hi - D hi; linarith⟩
  obtain ⟨p, hp, hz⟩ := intermediate_value_Icc hle hc h0
  refine ⟨p, hp, ?_⟩
  have : S p - D p = 0 := hz
  linarith

/-- Free entry and exit. `pr n` is each firm's economic profit when `n` firms are in the market.
`n` is real because the textbook model treats firms as divisible. Firms enter while profit is
positive and leave while it is negative; long-run equilibrium is a state where neither happens. -/
def longRunEq (pr : ℝ → ℝ) (n : ℝ) : Prop := ¬(0 < pr n) ∧ ¬(pr n < 0)

theorem longRun_zero (pr : ℝ → ℝ) (n : ℝ) (h : longRunEq pr n) : pr n = 0 := by
  obtain ⟨h1, h2⟩ := h
  have h1' := not_lt.mp h1
  have h2' := not_lt.mp h2
  linarith

/-- Such a state exists when profit varies continuously with the number of firms, from positive
(room for entrants) to negative (too many firms). -/
theorem longRun_exists (pr : ℝ → ℝ) (lo hi : ℝ) (hle : lo ≤ hi)
    (hc : ContinuousOn pr (Set.Icc lo hi)) (hlo : 0 < pr lo) (hhi : pr hi < 0) :
    ∃ n ∈ Set.Icc lo hi, longRunEq pr n := by
  obtain ⟨n, hn, hz⟩ := intermediate_value_Icc' hle hc (Set.mem_Icc.mpr ⟨hhi.le, hlo.le⟩)
  refine ⟨n, hn, ?_⟩
  unfold longRunEq; rw [hz]; exact ⟨lt_irrefl 0, lt_irrefl 0⟩

/-- When profit falls strictly as firms enter, the long-run size of the industry is unique. -/
theorem longRun_unique (pr : ℝ → ℝ) (hpr : StrictAnti pr) (n m : ℝ)
    (hn : longRunEq pr n) (hm : longRunEq pr m) : n = m :=
  hpr.injective ((longRun_zero pr n hn).trans (longRun_zero pr m hm).symm)

/-- With a whole number of firms, exit stops once each firm breaks even or better, and entry
stops once one more firm would not profit. -/
def wholeEq (pr : ℕ → ℝ) (n : ℕ) : Prop := 0 ≤ pr n ∧ pr (n + 1) ≤ 0

/-- In whole numbers, zero profit does not follow: incumbents can keep a positive profit that
one more entrant would destroy. -/
theorem whole_profit_positive : ¬∀ (pr : ℕ → ℝ) (n : ℕ), wholeEq pr n → pr n = 0 := by
  intro h
  have := h (fun n => 2 - (n : ℝ)) 1 ⟨by norm_num, by norm_num⟩
  norm_num at this

/-! ## Monopoly: linear demand `price = a - b q`, unit cost `c` -/

def profit (a b c q : ℝ) : ℝ := q * (a - b * q) - c * q
/-- The monopolist's output. -/
def monoQ (a b c : ℝ) : ℝ := (a - c) / (2 * b)
/-- The competitive output: price driven down to cost. -/
def compQ (a b c : ℝ) : ℝ := (a - c) / b

theorem mono_best (a b c : ℝ) (hb : 0 < b) (q : ℝ) :
    profit a b c q ≤ profit a b c (monoQ a b c) := by
  have hb' : b ≠ 0 := hb.ne'
  have h : profit a b c (monoQ a b c) - profit a b c q = b * (q - monoQ a b c) ^ 2 := by
    unfold profit monoQ; field_simp; ring
  nlinarith [mul_nonneg hb.le (sq_nonneg (q - monoQ a b c))]

theorem mono_profit_eq (a b c : ℝ) (hb : 0 < b) :
    profit a b c (monoQ a b c) = (a - c) ^ 2 / (4 * b) := by
  have hb' : b ≠ 0 := hb.ne'
  unfold profit monoQ; field_simp; ring

theorem mono_profit_pos (a b c : ℝ) (hb : 0 < b) (hac : c < a) :
    0 < profit a b c (monoQ a b c) := by
  rw [mono_profit_eq a b c hb]
  exact div_pos (pow_pos (sub_pos.mpr hac) 2) (by linarith)

theorem mono_price (a b c : ℝ) (hb : 0 < b) (hac : c < a) : c < a - b * monoQ a b c := by
  have hb' : b ≠ 0 := hb.ne'
  have : b * monoQ a b c = (a - c) / 2 := by unfold monoQ; field_simp
  rw [this]; linarith

theorem comp_profit_zero (a b c : ℝ) (hb : 0 < b) : profit a b c (compQ a b c) = 0 := by
  have hb' : b ≠ 0 := hb.ne'
  unfold profit compQ; field_simp; ring

/-- Consumer surplus under linear demand at output `q`. -/
def consumerSurplus (b q : ℝ) : ℝ := b * q ^ 2 / 2
/-- Consumer surplus plus producer profit at output `q`. -/
def totalSurplus (a b c q : ℝ) : ℝ := (a - c) * q - b * q ^ 2 / 2

theorem cs_mono (a b c : ℝ) (hb : 0 < b) :
    consumerSurplus b (monoQ a b c) = (a - c) ^ 2 / b / 8 := by
  have hb' : b ≠ 0 := hb.ne'
  unfold consumerSurplus monoQ; field_simp; ring

theorem cs_comp (a b c : ℝ) (hb : 0 < b) :
    consumerSurplus b (compQ a b c) = (a - c) ^ 2 / b / 2 := by
  have hb' : b ≠ 0 := hb.ne'
  unfold consumerSurplus compQ; field_simp

theorem ts_mono (a b c : ℝ) (hb : 0 < b) :
    totalSurplus a b c (monoQ a b c) = 3 * ((a - c) ^ 2 / b) / 8 := by
  have hb' : b ≠ 0 := hb.ne'
  unfold totalSurplus monoQ; field_simp; ring

theorem ts_comp (a b c : ℝ) (hb : 0 < b) :
    totalSurplus a b c (compQ a b c) = (a - c) ^ 2 / b / 2 := by
  have hb' : b ≠ 0 := hb.ne'
  unfold totalSurplus compQ; field_simp; ring

/-- Static comparison, same product: a monopoly leaves buyers some surplus, but less than
competition would, and destroys some total surplus. -/
theorem static_harm (a b c : ℝ) (hb : 0 < b) (hac : c < a) :
    0 < consumerSurplus b (monoQ a b c) ∧
      consumerSurplus b (monoQ a b c) < consumerSurplus b (compQ a b c) ∧
      totalSurplus a b c (monoQ a b c) < totalSurplus a b c (compQ a b c) := by
  have hk : 0 < (a - c) ^ 2 / b := div_pos (pow_pos (sub_pos.mpr hac) 2) hb
  rw [cs_mono a b c hb, cs_comp a b c hb, ts_mono a b c hb, ts_comp a b c hb]
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ## Two firms: a structure that is neither model (Cournot duopoly) -/

/-- Profit of a firm producing `q₁` while its rival produces `q₂`; price `a - b (q₁ + q₂)`. -/
def duoProfit (a b c q₁ q₂ : ℝ) : ℝ := q₁ * (a - b * (q₁ + q₂)) - c * q₁
def duoQ (a b c : ℝ) : ℝ := (a - c) / (3 * b)

theorem cournot_nash (a b c : ℝ) (hb : 0 < b) (q : ℝ) :
    duoProfit a b c q (duoQ a b c) ≤ duoProfit a b c (duoQ a b c) (duoQ a b c) := by
  have hb' : b ≠ 0 := hb.ne'
  have h : duoProfit a b c (duoQ a b c) (duoQ a b c) - duoProfit a b c q (duoQ a b c)
      = b * (q - duoQ a b c) ^ 2 := by
    unfold duoProfit duoQ; field_simp; ring
  nlinarith [mul_nonneg hb.le (sq_nonneg (q - duoQ a b c))]

theorem cournot_profit (a b c : ℝ) (hb : 0 < b) :
    duoProfit a b c (duoQ a b c) (duoQ a b c) = (a - c) ^ 2 / b / 9 := by
  have hb' : b ≠ 0 := hb.ne'
  unfold duoProfit duoQ; field_simp; ring

theorem duopoly_in_between (a b c : ℝ) (hb : 0 < b) (hac : c < a) :
    (∀ q, duoProfit a b c q (duoQ a b c) ≤ duoProfit a b c (duoQ a b c) (duoQ a b c)) ∧
      0 < duoProfit a b c (duoQ a b c) (duoQ a b c) ∧
      duoProfit a b c (duoQ a b c) (duoQ a b c) < profit a b c (monoQ a b c) := by
  have hk : 0 < (a - c) ^ 2 / b := div_pos (pow_pos (sub_pos.mpr hac) 2) hb
  have hm : profit a b c (monoQ a b c) = (a - c) ^ 2 / b / 4 := by
    rw [mono_profit_eq a b c hb]; field_simp
  refine ⟨cournot_nash a b c hb, ?_, ?_⟩
  · rw [cournot_profit a b c hb]; linarith
  · rw [cournot_profit a b c hb, hm]; linarith

/-! ## Every monopoly looks the same to an economist -/

inductive Origin
  | crushedRivals
  | stateLicense
  | innovation

structure Monopolist where
  origin : Origin
  a : ℝ
  b : ℝ
  c : ℝ

/-- The textbook outcome: output and price. It reads demand and cost, never the origin. -/
def Monopolist.outcome (m : Monopolist) : ℝ × ℝ :=
  (monoQ m.a m.b m.c, m.a - m.b * monoQ m.a m.b m.c)

theorem origin_irrelevant (m n : Monopolist) (ha : m.a = n.a) (hb : m.b = n.b) (hc : m.c = n.c) :
    m.outcome = n.outcome := by
  unfold Monopolist.outcome; rw [ha, hb, hc]

/-! ## Thiel's monopoly: no close substitute -/

/-- Products placed on a line of features. Two products are close substitutes when they are
less than `δ` apart. -/
structure Space (F : Type) where
  pos : F → ℝ
  δ : ℝ

def Space.closeSub {F : Type} (X : Space F) (f g : F) : Prop :=
  X.pos f - X.pos g < X.δ ∧ X.pos g - X.pos f < X.δ

/-- Thiel's monopoly: no other firm offers a close substitute. -/
def Space.monopoly {F : Type} (X : Space F) (f : F) : Prop := ∀ g, g ≠ f → ¬X.closeSub f g

inductive Firm3
  | paypal
  | british
  | indian
  deriving DecidableEq

/-- Castro Street, 2001: PayPal far from any restaurant; a new British place and a South Indian
place close together on the restaurant line. -/
def castroPos : Firm3 → ℝ
  | .paypal => 100
  | .british => 0
  | .indian => 1 / 2

def castro : Space Firm3 := ⟨castroPos, 1⟩

theorem castro_facts :
    castro.monopoly .paypal ∧ ¬castro.monopoly .british ∧ ¬castro.monopoly .indian := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    cases g with
    | paypal => exact absurd rfl hg
    | british => norm_num [Space.closeSub, castro, castroPos]
    | indian => norm_num [Space.closeSub, castro, castroPos]
  · intro h
    exact h .indian (by decide) (by norm_num [Space.closeSub, castro, castroPos])
  · intro h
    exact h .british (by decide) (by norm_num [Space.closeSub, castro, castroPos])

/-- Two monopolies never sit on the same spot: each solves its own problem. -/
theorem monopolies_apart {F : Type} (X : Space F) (hδ : 0 < X.δ) (f g : F)
    (hf : X.monopoly f) (hne : g ≠ f) : X.pos f ≠ X.pos g := by
  intro heq
  apply hf g hne
  unfold Space.closeSub
  rw [heq, sub_self]
  exact ⟨hδ, hδ⟩

/-- A trivial difference (the great-grandmother's naan) leaves both firms close substitutes. -/
theorem small_difference {F : Type} (X : Space F) (f g : F) (hne : g ≠ f)
    (hclose : X.closeSub f g) : ¬X.monopoly f ∧ ¬X.monopoly g :=
  ⟨fun h => h g hne hclose, fun h => h f (Ne.symm hne) ⟨hclose.2, hclose.1⟩⟩

/-- A spot where nobody else is: the British place in a town with no other restaurant nearby on
the line, and no buyers. -/
def isolatedPos : Firm3 → ℝ
  | .paypal => 100
  | .british => 50
  | .indian => 0

def isolated : Space Firm3 := ⟨isolatedPos, 1⟩

/-- Being alone is not the same as having buyers: no close substitute, and no revenue at any
price when demand is zero. -/
theorem alone_but_unwanted :
    ∃ (X : Space Firm3) (demand : Firm3 → ℝ),
      X.monopoly .british ∧ ∀ price : ℝ, price * demand .british = 0 := by
  refine ⟨isolated, fun _ => 0, ?_, fun p => by simp⟩
  intro g hg
  cases g with
  | paypal => norm_num [Space.closeSub, isolated, isolatedPos]
  | british => exact absurd rfl hg
  | indian => norm_num [Space.closeSub, isolated, isolatedPos]

/-- Search, May 2014: share is one measure, closeness of substitutes another. -/
inductive Engine
  | google
  | bing
  | yahoo
  deriving DecidableEq

def enginePos : Engine → ℝ
  | .google => 0
  | .bing => 2
  | .yahoo => 3

def search2014 : Space Engine := ⟨enginePos, 1⟩

def engineShare : Engine → ℚ
  | .google => 68
  | .bing => 19
  | .yahoo => 10

theorem rivals_without_substitutes :
    search2014.monopoly .google ∧ 0 < engineShare .bing ∧ 0 < engineShare .yahoo := by
  refine ⟨?_, by norm_num [engineShare], by norm_num [engineShare]⟩
  intro g hg
  cases g with
  | google => exact absurd rfl hg
  | bing => norm_num [Space.closeSub, search2014, enginePos]
  | yahoo => norm_num [Space.closeSub, search2014, enginePos]

/-! ## Capitalism and competition -/

/-- A firm's books. `rate` is the normal return on capital: what the owners could earn elsewhere. -/
structure Books where
  revenue : ℝ
  explicitCost : ℝ
  capital : ℝ
  rate : ℝ

def Books.accounting (f : Books) : ℝ := f.revenue - f.explicitCost
/-- Economic profit: accounting profit less the normal return on the capital tied up. -/
def Books.economic (f : Books) : ℝ := f.accounting - f.rate * f.capital
/-- Capital next year if the owners reinvest a share `s` of accounting profit. -/
def Books.nextCapital (f : Books) (s : ℝ) : ℝ := f.capital + s * f.accounting

/-- As stated: with zero economic profit, capital cannot accumulate. -/
def noAccumulation : Prop :=
  ∀ (f : Books) (s : ℝ), 0 ≤ s → f.economic = 0 → f.nextCapital s ≤ f.capital

theorem noAccumulation_refuted : ¬noAccumulation := by
  intro h
  have := h ⟨105, 100, 100, 1 / 20⟩ 1 (by norm_num)
    (by norm_num [Books.economic, Books.accounting])
  norm_num [Books.nextCapital, Books.accounting] at this

/-- Repaired: with zero economic profit capital still grows, but only at the normal rate. -/
def accumulationAtNormalRate : Prop :=
  ∀ (f : Books) (s : ℝ), f.economic = 0 → f.nextCapital s = f.capital * (1 + s * f.rate)

theorem accumulation_at_normal_rate : accumulationAtNormalRate := by
  intro f s h
  unfold Books.economic at h
  unfold Books.nextCapital
  have : f.accounting = f.rate * f.capital := by linarith
  rw [this]; ring

/-! ## "Closer to one extreme" -/

/-- On a scale from perfect competition (0) to monopoly (1), every point except the midpoint is
closer to one end than to the other. -/
theorem closer_to_an_end (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (hx : x ≠ 1 / 2) :
    |x - 0| < |x - 1| ∨ |x - 1| < |x - 0| := by
  have e0 : |x - 0| = x := by rw [sub_zero, abs_of_nonneg h0]
  have e1 : |x - 1| = 1 - x := by rw [abs_of_nonpos (by linarith)]; ring
  rw [e0, e1]
  rcases lt_or_gt_of_ne hx with h | h
  · left; linarith
  · right; linarith

/-! ## Market definitions: unions and intersections

A market is a finite set of demand segments. `size i` is total spending in segment `i`,
`sales i` the firm's part of it. -/

structure Segments (ι : Type) where
  size : ι → ℝ
  sales : ι → ℝ

def Segments.share {ι : Type} (S : Segments ι) (M : Finset ι) : ℝ :=
  (∑ i ∈ M, S.sales i) / ∑ i ∈ M, S.size i

theorem mediant_le {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (h : c / d ≤ a / b) :
    (a + c) / (b + d) ≤ a / b := by
  rw [div_le_div_iff₀ hd hb] at h
  rw [div_le_div_iff₀ (by linarith) hb]
  nlinarith

/-- The monopolist's union: adding segments where the firm's share is lower lowers its share. -/
theorem union_lowers_share {ι : Type} [DecidableEq ι] (S : Segments ι) (A B : Finset ι)
    (hdisj : Disjoint A B) (hA : 0 < ∑ i ∈ A, S.size i) (hB : 0 < ∑ i ∈ B, S.size i)
    (hlow : S.share B ≤ S.share A) : S.share (A ∪ B) ≤ S.share A := by
  unfold Segments.share at *
  rw [Finset.sum_union hdisj, Finset.sum_union hdisj]
  exact mediant_le hA hB hlow

theorem sales_sum_eq {ι : Type} [DecidableEq ι] (S : Segments ι) (A B : Finset ι) (hsub : A ⊆ B)
    (hsales : ∀ i ∈ B, i ∉ A → S.sales i = 0) :
    ∑ i ∈ B, S.sales i = ∑ i ∈ A, S.sales i := by
  rw [← Finset.sum_sdiff hsub (f := S.sales)]
  have hz : ∑ i ∈ B \ A, S.sales i = 0 := Finset.sum_eq_zero fun i hi => by
    rw [Finset.mem_sdiff] at hi; exact hsales i hi.1 hi.2
  rw [hz, zero_add]

/-- The non-monopolist's narrowing: if all the firm's sales lie in a smaller market, its share
there is at least its share in the larger one. -/
theorem narrow_raises_share {ι : Type} [DecidableEq ι] (S : Segments ι) (A B : Finset ι)
    (hsub : A ⊆ B) (hsize : ∀ i ∈ B, 0 ≤ S.size i) (hsales : ∀ i ∈ B, i ∉ A → S.sales i = 0)
    (hpos : 0 < ∑ i ∈ A, S.size i) (hnn : 0 ≤ ∑ i ∈ A, S.sales i) :
    S.share B ≤ S.share A := by
  unfold Segments.share
  have hden : ∑ i ∈ A, S.size i ≤ ∑ i ∈ B, S.size i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hsize i hi)
  rw [sales_sum_eq S A B hsub hsales]
  exact div_le_div_of_nonneg_left hnn hpos hden

/-- The intersection lie: narrowing to `A ∩ B` (where all sales are) never lowers the share. -/
theorem intersection_raises_share {ι : Type} [DecidableEq ι] (S : Segments ι) (A B : Finset ι)
    (hsize : ∀ i ∈ A, 0 ≤ S.size i) (hsales : ∀ i ∈ A, i ∉ A ∩ B → S.sales i = 0)
    (hpos : 0 < ∑ i ∈ A ∩ B, S.size i) (hnn : 0 ≤ ∑ i ∈ A ∩ B, S.sales i) :
    S.share A ≤ S.share (A ∩ B) :=
  narrow_raises_share S (A ∩ B) A Finset.inter_subset_left hsize hsales hpos hnn

/-- Three nested markets (British food in Palo Alto ⊆ Palo Alto restaurants ⊆ restaurants in
Palo Alto and nearby towns): each widening can only lower the share. -/
theorem nested_shares {ι : Type} [DecidableEq ι] (S : Segments ι) (M₁ M₂ M₃ : Finset ι)
    (h12 : M₁ ⊆ M₂) (h23 : M₂ ⊆ M₃) (hsize : ∀ i ∈ M₃, 0 ≤ S.size i)
    (hsales : ∀ i ∈ M₃, i ∉ M₁ → S.sales i = 0) (hpos : 0 < ∑ i ∈ M₁, S.size i)
    (hnn : 0 ≤ ∑ i ∈ M₁, S.sales i) :
    S.share M₃ ≤ S.share M₂ ∧ S.share M₂ ≤ S.share M₁ := by
  have hpos2 : 0 < ∑ i ∈ M₂, S.size i := lt_of_lt_of_le hpos
    (Finset.sum_le_sum_of_subset_of_nonneg h12 (fun i hi _ => hsize i (h23 hi)))
  have hs12 : ∀ i ∈ M₂, i ∉ M₁ → S.sales i = 0 := fun i hi hni => hsales i (h23 hi) hni
  have hnn2 : 0 ≤ ∑ i ∈ M₂, S.sales i := by
    rw [sales_sum_eq S M₁ M₂ h12 hs12]; exact hnn
  refine ⟨?_, narrow_raises_share S M₁ M₂ h12 (fun i hi => hsize i (h23 hi)) hs12 hpos hnn⟩
  exact narrow_raises_share S M₂ M₃ h23 hsize
    (fun i hi hni => hsales i hi (fun h1 => hni (h12 h1))) hpos2 hnn2

/-- Dominating by definition: a "market" made of the firm's own sales gives it a 100% share. -/
theorem niche_share_one {ι : Type} (S : Segments ι) (M : Finset ι)
    (hown : ∀ i ∈ M, S.sales i = S.size i) (hpos : 0 < ∑ i ∈ M, S.size i) :
    S.share M = 1 := by
  unfold Segments.share
  rw [Finset.sum_congr rfl hown]
  exact div_self hpos.ne'

/-- And a union with a big enough market pushes any share below any positive bound. -/
theorem share_vanishes (a b ε : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hε : 0 < ε) :
    ∃ X : ℝ, 0 ≤ X ∧ a / (b + X) < ε := by
  have hX : 0 ≤ a / ε := div_nonneg ha hε.le
  refine ⟨a / ε, hX, ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  have h : ε * (a / ε) = a := by rw [mul_comm]; exact div_mul_cancel₀ a hε.ne'
  nlinarith

/-! ## Google's figures under each framing -/

def googleSearchShare : ℚ := 68
def microsoftSearchShare : ℚ := 19
def yahooSearchShare : ℚ := 10

def usSearchAds : ℚ := 17
def usOnlineAds : ℚ := 37
def usAds : ℚ := 150
def globalAds : ℚ := 495
/-- Revenue from Google's products other than search advertising, 2012. -/
def googleOther : ℚ := 235 / 100
def consumerTech : ℚ := 964
/-- Google's search-advertising revenue: 95% of its $50 billion. -/
def googleSearchAdRevenue : ℚ := googleRevenue * 95 / 100

theorem search_shares_fig :
    googleSearchShare + microsoftSearchShare + yahooSearchShare ≤ 100 := by
  norm_num [googleSearchShare, microsoftSearchShare, yahooSearchShare]

theorem ad_markets_nested_fig : usSearchAds ≤ usOnlineAds ∧ usOnlineAds ≤ usAds ∧ usAds ≤ globalAds := by
  norm_num [usSearchAds, usOnlineAds, usAds, globalAds]

theorem us_search_share_fig :
    335 / 10000 ≤ usSearchAds / globalAds ∧ usSearchAds / globalAds < 345 / 10000 := by
  norm_num [usSearchAds, globalAds]

/-- As stated: in the "even if" scenario Google's revenue is at least what it already earns
from search ads, and its share of global advertising is still at most 3.4% (rounded). -/
def adShareCeiling : Prop :=
  ∀ scenario : ℚ, googleSearchAdRevenue ≤ scenario → scenario / globalAds < 345 / 10000

theorem adShareCeiling_refuted : ¬adShareCeiling := by
  intro h
  have := h googleSearchAdRevenue le_rfl
  norm_num [googleSearchAdRevenue, googleRevenue, globalAds] at this

/-- Repaired: the U.S. search-ad market is 3.4% of global advertising, and Google's own share of
global advertising, by the book's figures, is between 9.5% and 10%. -/
def adShareRepaired : Prop :=
  (335 / 10000 ≤ usSearchAds / globalAds ∧ usSearchAds / globalAds < 345 / 10000) ∧
    (95 / 1000 ≤ googleSearchAdRevenue / globalAds ∧ googleSearchAdRevenue / globalAds < 1 / 10)

theorem adShare_repaired : adShareRepaired := by
  unfold adShareRepaired
  norm_num [usSearchAds, globalAds, googleSearchAdRevenue, googleRevenue]

theorem ninety_five_fig :
    945 / 1000 ≤ (googleRevenue - googleOther) / googleRevenue ∧
      (googleRevenue - googleOther) / googleRevenue < 955 / 1000 := by
  norm_num [googleRevenue, googleOther]

theorem consumer_tech_fig :
    (235 / 100000 ≤ googleOther / consumerTech ∧ googleOther / consumerTech < 245 / 100000) ∧
      ∀ x : ℚ, x / consumerTech < 24 / 10000 ↔ x < 23136 / 10000 := by
  refine ⟨by norm_num [googleOther, consumerTech], fun x => ?_⟩
  rw [div_lt_iff₀ (by norm_num [consumerTech])]
  norm_num [consumerTech]

/-! ## Ruthless people: no slack under competition -/

/-- A firm earning zero economic profit at the going wage makes a loss at any higher wage. -/
theorem wage_squeeze (revenue other L w₀ w : ℝ) (hL : 0 < L)
    (hzero : revenue - other - w₀ * L = 0) (hw : w₀ < w) : revenue - other - w * L < 0 := by
  nlinarith

/-- Slack: what a firm can spend on aims other than money (better pay, ethics, long-term research)
without making a loss. -/
def canAfford (profitNow funding spend : ℝ) : Prop := spend ≤ profitNow + funding

theorem slack_facts :
    (∀ spend : ℝ, 0 < spend → ¬canAfford 0 0 spend) ∧
      (∀ p : ℝ, 0 < p → ∃ spend, 0 < spend ∧ canAfford p 0 spend) := by
  refine ⟨fun s hs h => ?_, fun p hp => ⟨p, hp, ?_⟩⟩
  · unfold canAfford at h; linarith
  · unfold canAfford; linarith

/-- Outside money does not escape the point: investors fund at most the present value of the
economic profit they expect, which is zero under perfect competition. -/
theorem only_monopoly_profits (profitNow futurePV funding spend : ℝ)
    (hfund : funding ≤ futurePV) (hnow : profitNow = 0) (hfut : futurePV = 0)
    (hspend : 0 < spend) : ¬canAfford profitNow funding spend := by
  unfold canAfford; intro h; linarith

/-! ## Monopoly capitalism -/

/-- A fixed board: when the total value of the properties is fixed, one player's gain is
another's loss. -/
theorem fixed_board {n : ℕ} (v v' : Fin n → ℝ) (hsum : ∑ i, v' i = ∑ i, v i) (j : Fin n)
    (hj : v j < v' j) : ∃ k, k ≠ j ∧ v' k < v k := by
  by_contra h
  have h : ∀ k, k ≠ j → v k ≤ v' k := fun k hk => not_lt.mp fun hlt => h ⟨k, hk, hlt⟩
  have hlt : ∑ i, v i < ∑ i, v' i := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hij : i = j
      · rw [hij]; exact hj.le
      · exact h i hij
    · exact ⟨j, Finset.mem_univ _, hj⟩
  linarith

/-- A history: `p t` is progress by time `t` with the incumbent, `q t` without it. The incumbent
is replaced at time `T`: from then on the two paths agree. -/
def replacedAt (p q : ℕ → ℝ) (T : ℕ) : Prop := ∀ t, T ≤ t → p t = q t
def holdsBack (p q : ℕ → ℝ) : Prop := ∃ t, p t < q t

/-- As stated: being replaced in the end shows the incumbent did not hold progress back. -/
def replacementShowsNoHoldBack : Prop :=
  ∀ (p q : ℕ → ℝ) (T : ℕ), replacedAt p q T → ¬holdsBack p q

theorem replacement_refuted : ¬replacementShowsNoHoldBack := by
  intro h
  apply h (fun t => if t < 10 then 0 else (t : ℝ)) (fun t => (t : ℝ)) 10
  · intro t ht
    have : ¬t < 10 := by omega
    simp [this]
  · exact ⟨5, by norm_num⟩

def stallsForever (p : ℕ → ℝ) (t₀ : ℕ) : Prop := ∀ t, t₀ ≤ t → p t = p t₀

/-- Repaired: replacement does show that no incumbent stops progress for good. -/
def replacementShowsNoPermanentStall : Prop :=
  ∀ (p q : ℕ → ℝ) (T t₀ : ℕ), StrictMono q → replacedAt p q T → ¬stallsForever p t₀

theorem replacement_repaired : replacementShowsNoPermanentStall := by
  intro p q T t₀ hq hrep hstall
  have hT : T ≤ max T t₀ := le_max_left _ _
  have ht : t₀ ≤ max T t₀ := le_max_right _ _
  have h1 : p (max T t₀ + 1) = p t₀ := hstall _ (by omega)
  have h2 : p (max T t₀) = p t₀ := hstall _ ht
  have h3 : p (max T t₀ + 1) = q (max T t₀ + 1) := hrep _ (by omega)
  have h4 : p (max T t₀) = q (max T t₀) := hrep _ hT
  have h5 : q (max T t₀) < q (max T t₀ + 1) := hq (Nat.lt_succ_self _)
  linarith

/-- A firm innovates when the profit it expects covers the cost of research. -/
def innovates (expectedProfit cost : ℝ) : Prop := cost ≤ expectedProfit

/-- In competitive equilibrium (zero profit) no costly research pays; a monopoly whose profit
under linear demand covers the cost does innovate. -/
theorem incentive (cost : ℝ) (hc : 0 < cost) :
    (∀ (pr : ℝ → ℝ) (n : ℝ), longRunEq pr n → ¬innovates (pr n) cost) ∧
      ∀ a b c : ℝ, 0 < b → cost ≤ (a - c) ^ 2 / (4 * b) →
        innovates (profit a b c (monoQ a b c)) cost := by
  refine ⟨fun pr n h hi => ?_, fun a b c hb h => ?_⟩
  · unfold innovates at hi
    rw [longRun_zero pr n h] at hi
    linarith
  · unfold innovates
    rw [mono_profit_eq a b c hb]
    exact h

/-- Present value of `T` years of monopoly profit `p`, discounted by `δ` per year. -/
def pv (p δ : ℝ) (T : ℕ) : ℝ := ∑ t ∈ Finset.range T, p * δ ^ t

/-- Durable but finite: a monopoly that lasts one year does not pay for the research; one that
lasts twenty does, and is still replaced afterwards. -/
theorem durable_but_finite :
    ∃ p δ cost : ℝ, 0 < cost ∧ ¬innovates (pv p δ 1) cost ∧ innovates (pv p δ 20) cost := by
  refine ⟨1, 9 / 10, 5, by norm_num, ?_, ?_⟩
  · norm_num [innovates, pv]
  · norm_num [innovates, pv, Finset.sum_range_succ]

/-- Literal reading: in long-run competitive equilibrium firms die (fold). False. -/
def equilibriumKills : Prop := ∀ (pr : ℝ → ℝ) (n : ℝ), longRunEq pr n → pr n < 0

theorem equilibriumKills_refuted : ¬equilibriumKills := by
  intro h
  have := h (fun _ => 0) 0 (And.intro (lt_irrefl 0) (lt_irrefl 0))
  exact lt_irrefl 0 this

/-- The book's own gloss: in equilibrium a firm is replaceable: with profit falling as firms
enter, the industry's long-run size is unique, so entry undoes any exit. -/
def equilibriumReplaceable : Prop :=
  ∀ (pr : ℝ → ℝ), StrictAnti pr → ∀ n m, longRunEq pr n → longRunEq pr m → n = m

theorem equilibrium_replaceable : equilibriumReplaceable :=
  fun pr h n m hn hm => longRun_unique pr h n m hn hm

/-- "Successful exactly to the extent that it does something others cannot": success is a
function of uniqueness that is zero at zero. Then success needs uniqueness. -/
theorem success_needs_uniqueness {F : Type} (success uniq : F → ℝ) (g : ℝ → ℝ)
    (hext : ∀ f, success f = g (uniq f)) (h0 : g 0 = 0) (hnn : ∀ f, 0 ≤ uniq f)
    (f : F) (hs : 0 < success f) : 0 < uniq f := by
  rcases (hnn f).lt_or_eq with h | h
  · exact h
  · rw [hext, ← h, h0] at hs; exact absurd hs (lt_irrefl 0)

/-! ## Happy and failed companies -/

/-- The chapter's opening: success needs creating value and capturing some of it; capturing
needs escaping competition. -/
structure Venture where
  createsValue : Bool
  escapesCompetition : Bool

def Venture.succeeds (v : Venture) : Prop :=
  v.createsValue = true ∧ v.escapesCompetition = true

/-- With escaping competition read as merely having no close substitute: every failed company
failed to escape competition. False. -/
def failedAllSame : Prop := ∀ v : Venture, ¬v.succeeds → v.escapesCompetition = false

theorem failedAllSame_refuted : ¬failedAllSame := by
  intro h
  have := h ⟨false, true⟩ (by simp [Venture.succeeds])
  simp at this

/-- In the book's sense, escaping competition means a monopoly in a real market ("so good at
what it does"), which includes creating value people want. Read that way, every failed company
failed at it, by definition. -/
def failedAllSameRepaired : Prop :=
  ∀ v : Venture, ¬v.succeeds → ¬(v.createsValue = true ∧ v.escapesCompetition = true)

theorem failedAllSame_repaired : failedAllSameRepaired := fun _ h => h

inductive Cause
  | earnedMonopoly
  | failedToEscape
  deriving DecidableEq

/-- The closing paragraph as a model: every happy company earned a monopoly, each by solving its
own problem; every failed company failed to escape competition. -/
structure TolstoyModel (C : Type) where
  happy : C → Prop
  cause : C → Cause
  problem : C → ℕ
  happy_cause : ∀ c, happy c → cause c = .earnedMonopoly
  failed_cause : ∀ c, ¬happy c → cause c = .failedToEscape
  happy_distinct : ∀ c d, happy c → happy d → c ≠ d → problem c ≠ problem d

/-- Read as the opposite of Tolstoy on the feature Tolstoy uses, the cause of the outcome: happy
companies would differ in why they are happy. -/
def happyDifferInCause : Prop :=
  ∀ (C : Type) (M : TolstoyModel C) (c d : C),
    M.happy c → M.happy d → c ≠ d → M.cause c ≠ M.cause d

/-- Two happy companies, two problems. -/
def twoHappy : TolstoyModel Bool where
  happy := fun _ => True
  cause := fun _ => .earnedMonopoly
  problem := fun b => if b then 1 else 0
  happy_cause := fun _ _ => rfl
  failed_cause := fun _ h => absurd trivial h
  happy_distinct := by
    intro c d _ _ hne
    cases c <;> cases d <;> simp_all

theorem happyDifferInCause_refuted : ¬happyDifferInCause := by
  intro h
  exact h Bool twoHappy true false trivial trivial (by decide) rfl

/-- Repaired: happy companies share their cause and differ in the problem they solve; failed
companies share their cause. -/
def tolstoyRepaired : Prop :=
  ∀ (C : Type) (M : TolstoyModel C) (c d : C),
    (M.happy c → M.happy d → M.cause c = M.cause d) ∧
      (M.happy c → M.happy d → c ≠ d → M.problem c ≠ M.problem d) ∧
      (¬M.happy c → ¬M.happy d → M.cause c = M.cause d)

theorem tolstoy_repaired : tolstoyRepaired := by
  intro C M c d
  refine ⟨fun hc hd => ?_, M.happy_distinct c d, fun hc hd => ?_⟩
  · rw [M.happy_cause c hc, M.happy_cause d hd]
  · rw [M.failed_cause c hc, M.failed_cause d hd]

/-! ## One model for the whole chapter -/

/-- The premises the chapter's arguments use, gathered so that one model can satisfy them all. -/
structure World where
  a : ℝ
  b : ℝ
  c : ℝ
  pr : ℝ → ℝ
  lo : ℝ
  hi : ℝ
  X : Space Firm3
  airlines : Business
  google : Business
  g : ℝ → ℝ
  rate : ℝ
  tm : TolstoyModel Bool

def World.premises (w : World) : Prop :=
  0 < w.b ∧ w.c < w.a ∧
    w.lo ≤ w.hi ∧ ContinuousOn w.pr (Set.Icc w.lo w.hi) ∧ 0 < w.pr w.lo ∧ w.pr w.hi < 0 ∧
    StrictAnti w.pr ∧
    0 < w.X.δ ∧ w.X.monopoly .paypal ∧ ¬w.X.monopoly .british ∧
    200 ≤ w.airlines.created ∧ w.google.created < w.airlines.created ∧
    0 < w.airlines.captured ∧ w.airlines.captured < w.google.captured ∧
    w.g 0 = 0 ∧ StrictMono w.g ∧ 0 < w.rate ∧
    w.tm.happy true ∧ w.tm.happy false

def theWorld : World where
  a := 2
  b := 1
  c := 1
  pr := fun n => 1 - n
  lo := 0
  hi := 2
  X := castro
  airlines := ⟨200, 148 / 445⟩
  google := ⟨100, 21 / 2⟩
  g := id
  rate := 1 / 20
  tm := twoHappy

theorem theWorld_ok : theWorld.premises := by
  unfold World.premises
  refine ⟨by norm_num [theWorld], by norm_num [theWorld], by norm_num [theWorld], ?_,
    by norm_num [theWorld], by norm_num [theWorld], ?_, by norm_num [theWorld, castro],
    castro_facts.1, castro_facts.2.1, by norm_num [theWorld], by norm_num [theWorld],
    by norm_num [theWorld], by norm_num [theWorld], rfl, strictMono_id,
    by norm_num [theWorld], trivial, trivial⟩
  · show ContinuousOn (fun n : ℝ => 1 - n) (Set.Icc 0 2)
    exact (continuous_const.sub continuous_id).continuousOn
  · intro x y hxy
    show 1 - y < 1 - x
    linarith

/-! ## The ledger -/

open ZeroToLean in
def ledger : List Claim := [
  -- All Happy Companies Are Different
  { id := "ch03.which-company-question", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "The business form of the contrarian question: what valuable company is nobody building?",
    kind := .normative, reading := "A guiding question; recorded as the chapter's starting point.",
    prop := True, verdict := .premise },
  { id := "ch03.create-vs-capture", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "A company can create a lot of value without becoming valuable itself; it must also capture some of the value it creates.",
    kind := .definition,
    reading := "A business has two numbers, value created and value captured. The claim is that they can come apart. Witness: one firm creating 200 and capturing 1/3 (about the airlines' implied profit), another creating 100 and capturing 10.5 (Google's profit); the 200 and 100 are placeholders, since the book gives no measure of value created.",
    prop := ∃ x y : Business, y.created < x.created ∧ x.captured < y.captured,
    verdict := .witnessed create_not_capture },
  { id := "ch03.value-created", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "U.S. airlines serve millions of passengers and create hundreds of billions of dollars of value a year; Google creates less value than they do.",
    kind := .empirical,
    reading := "Recorded as an assumption. The book gives no measure of value created.",
    prop := True, verdict := .premise,
    note := "Revenue cannot stand in for value created here: by the chapter's figures 95% of Google's revenue comes from search advertising, paid by advertisers rather than by the searchers it serves. The comparison rests on assertion." },
  { id := "ch03.big-but-bad", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "Even very big businesses can be bad businesses: the airlines took in $160 billion in 2012 and kept almost none of it.",
    kind := .numeric,
    reading := "The printed 2012 figures ($160bn revenue, $178 a trip, 37¢ profit a trip) recomputed against the printed words: implied trips are $160bn / $178, implied profit is $160bn × 37¢ / $178.",
    prop := 8 * 10 ^ 8 < impliedTrips ∧ impliedTrips < 9 * 10 ^ 8 ∧
      33 / 100 < airlineProfit ∧ airlineProfit < 34 / 100,
    verdict := .computed big_but_bad_fig,
    note := "About 900 million one-way trips, consistent with 'millions of passengers', and about $0.33bn of profit on $160bn of revenue: 'almost none' holds." },
  { id := "ch03.airline-margin", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "In 2012 the average one-way fare was $178 and the airlines made 37 cents per passenger trip.",
    kind := .numeric,
    reading := "Recorded as an assumption. The book prints no figure derived from these two alone; they are inputs to ch03.hundred-times-margin.",
    prop := True, verdict := .premise,
    note := "Our arithmetic: a margin of 0.37 / 178, about 0.21%, taking revenue per trip to be the fare." },
  { id := "ch03.google-profit", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "Google brought in $50 billion in 2012 and kept 21% of it as profit.",
    kind := .numeric,
    reading := "Recorded as an assumption. The book prints no figure derived from these two alone; they are inputs to ch03.google-captures-more.",
    prop := True, verdict := .premise,
    note := "Our arithmetic: 0.21 × $50bn = $10.5bn of profit." },
  { id := "ch03.hundred-times-margin", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "Google's 21% margin was more than 100 times the airline industry's margin that year.",
    kind := .numeric,
    reading := "The airline margin is the per-trip figure 0.37 / 178; the ratio is checked between 100 and 102.",
    prop := 100 * airlineMargin < googleMargin ∧ googleMargin < 102 * airlineMargin,
    verdict := .computed hundred_times_fig,
    note := "The ratio is about 101: true, but with little room. If non-fare revenue (bags, cargo) were counted, the airline margin would be lower and the ratio higher." },
  { id := "ch03.google-captures-more", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "Google captures far more value than the airlines.",
    kind := .numeric,
    reading := "Captured value read as profit: Google 0.21 × 50 against airlines 160 × 0.37 / 178.",
    prop := 30 * airlineProfit < googleProfit ∧ googleProfit < 32 * airlineProfit,
    verdict := .computed captures_more_fig,
    note := "About 31 times more: $10.5bn against about $0.33bn." },
  { id := "ch03.google-worth-three-times", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "Google is worth three times more than every U.S. airline combined.",
    kind := .empirical,
    reading := "No market values are printed, so the ratio cannot be recomputed; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch03.two-models", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "Economists explain the difference with two simplified models, perfect competition and monopoly, which are opposites.",
    kind := .framework,
    reading := "Same linear demand and cost in both. At the competitive output (price = cost) profit is zero; at the monopoly output profit is positive.",
    prop := ∀ a b c : ℝ, 0 < b → c < a →
      profit a b c (compQ a b c) = 0 ∧ 0 < profit a b c (monoQ a b c),
    verdict := .proved fun a b c hb hac => ⟨comp_profit_zero a b c hb, mono_profit_pos a b c hb hac⟩ },
  { id := "ch03.supply-meets-demand", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "Perfectly competitive markets reach equilibrium when producer supply meets consumer demand.",
    kind := .definition,
    reading := "Continuous supply and demand curves; supply starts at or below demand and ends at or above it. Then some price clears the market.",
    prop := ∀ (S D : ℝ → ℝ) (lo hi : ℝ), lo ≤ hi → ContinuousOn S (Set.Icc lo hi) →
      ContinuousOn D (Set.Icc lo hi) → S lo ≤ D lo → D hi ≤ S hi →
      ∃ p ∈ Set.Icc lo hi, S p = D p,
    verdict := .proved fun S D lo hi hle hS hD hlo hhi =>
      supply_meets_demand S D lo hi hle hS hD hlo hhi },
  { id := "ch03.price-takers", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "In perfect competition firms sell identical products, have no market power, and must sell at the market price.",
    kind := .definition,
    reading := "Recorded as an assumption (the textbook definition). Modelled as buyers taking the cheapest of identical offers, so a seller priced above the market sells nothing (price_taker), which holds by construction.",
    prop := True, verdict := .premise },
  { id := "ch03.free-entry-zero-profit", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "Profits draw entrants who drive prices down; losses make firms fold. In the long run no firm under perfect competition makes an economic profit.",
    kind := .argument,
    reading := "Profit per firm is a function of the number of firms (a real number). Firms enter while profit is positive and leave while it is negative. Equilibrium: neither happens. Existence: profit varies continuously from positive to negative.",
    prop := (∀ (pr : ℝ → ℝ) (n : ℝ), longRunEq pr n → pr n = 0) ∧
      (∀ (pr : ℝ → ℝ) (lo hi : ℝ), lo ≤ hi → ContinuousOn pr (Set.Icc lo hi) →
        0 < pr lo → pr hi < 0 → ∃ n ∈ Set.Icc lo hi, longRunEq pr n),
    verdict := .proved ⟨longRun_zero, longRun_exists⟩,
    note := "Valid. The model needs free entry and exit, firms small enough to count as divisible, and profit that responds continuously to entry. See the next claim for what happens with whole firms." },
  { id := "ch03.zero-profit-needs-divisibility", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "(Check on the previous claim.) Does zero long-run profit survive when firms come in whole numbers?",
    kind := .argument,
    reading := "With whole firms, equilibrium means incumbents break even or better and one more entrant would not profit. A counter-model shows zero profit does not follow.",
    prop := ¬∀ (pr : ℕ → ℝ) (n : ℕ), wholeEq pr n → pr n = 0,
    verdict := .proved whole_profit_positive,
    note := "No: incumbents can keep a positive profit that one more entrant would wipe out. The book's statement is the textbook limit with many small firms; it is not a flaw, but the zero is exact only in that limit." },
  { id := "ch03.monopoly-sets-price", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "A monopoly owns its market, sets its own price, and picks the quantity and price that maximize its profit.",
    kind := .definition,
    reading := "Linear demand price = a − b·q, unit cost c, a > c, b > 0. The monopolist's output (a − c)/(2b) beats every other output, its price is above cost, and its profit is positive.",
    prop := ∀ a b c : ℝ, 0 < b → c < a →
      (∀ q, profit a b c q ≤ profit a b c (monoQ a b c)) ∧
        c < a - b * monoQ a b c ∧ 0 < profit a b c (monoQ a b c),
    verdict := .proved fun a b c hb hac =>
      ⟨mono_best a b c hb, mono_price a b c hb hac, mono_profit_pos a b c hb hac⟩ },
  { id := "ch03.every-monopoly-alike", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "To an economist every monopoly looks the same, whether it crushed rivals, got a state license, or innovated its way to the top.",
    kind := .definition,
    reading := "Recorded as an assumption: a description of the textbook model. Its outcome is a function of demand and cost only, so a monopolist's origin cannot matter (origin_irrelevant holds by construction).",
    prop := True, verdict := .premise },
  { id := "ch03.thiel-monopoly", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "In this book a monopoly is a company so good at what it does that no other firm can offer a close substitute.",
    kind := .definition,
    reading := "Products sit on a feature line; a close substitute is one less than δ away. A model (positions chosen by us) shows the definition is not empty and does not apply to everyone: on Castro Street PayPal is a monopoly and the two restaurants are not.",
    prop := castro.monopoly .paypal ∧ ¬castro.monopoly .british ∧ ¬castro.monopoly .indian,
    verdict := .witnessed castro_facts,
    note := "This is a different sense from the economist's monopoly two paragraphs earlier, which is about market power whatever its source. The chapter keeps the two apart." },
  { id := "ch03.google-left-search-rivals", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "Google went from 0 to 1 and has not competed in search since it pulled away from Microsoft and Yahoo! in the early 2000s.",
    kind := .empirical, reading := "Recorded as an assumption. See ch04.search-war-vs-ch3 for the tension with Chapter 4.",
    prop := True, verdict := .premise },
  { id := "ch03.competition-mythologized", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "Americans mythologize competition and credit it with saving them from socialist bread lines.",
    kind := .empirical, reading := "A claim about attitudes; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch03.capitalism-vs-competition", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "Capitalism and competition are opposites: capitalism rests on accumulating capital, but under perfect competition all profits are competed away.",
    kind := .argument,
    reading := "'Profits' read as economic profit, the sense set up one paragraph earlier. Accumulation read as capital growing from reinvested earnings. As stated: with zero economic profit, capital cannot grow.",
    prop := noAccumulation,
    verdict := .repaired accumulationAtNormalRate noAccumulation_refuted accumulation_at_normal_rate,
    flaw := some .equivocation,
    note := "Zero economic profit still pays capital its normal return, so a competitive firm that reinvests grows its capital (100 → 105 at a 5% normal return in the counter-model). What competition removes is growth faster than the normal rate: with zero economic profit capital grows by exactly s·r. 'Profit' slides from economic profit to all returns on capital." },
  { id := "ch03.no-commodity-business", chapter := .ch 3,
    section_ := "All Happy Companies Are Different",
    text := "If you want to create and capture lasting value, do not build an undifferentiated commodity business.",
    kind := .normative,
    reading := "Advice; recorded as an assumption. It rests on ch03.free-entry-zero-profit: an undifferentiated business with free entry ends in long-run equilibrium, where profit is zero.",
    prop := True, verdict := .premise,
    note := "A commodity business protected from entry (a cartel, a license) is outside the free-entry model." },
  -- Lies People Tell
  { id := "ch03.hard-to-measure", chapter := .ch 3, section_ := "Lies People Tell",
    text := "How much of the world is monopolistic is hard to say, because talk about it is confused and both monopolists and competitors have reasons to bend the truth.",
    kind := .empirical, reading := "Recorded as an assumption; the two lies are formalized below.",
    prop := True, verdict := .premise },
  { id := "ch03.closer-to-an-extreme", chapter := .ch 3, section_ := "Lies People Tell",
    text := "Reality is more binary than it looks: most businesses are much closer to one extreme, competition or monopoly, than we realize.",
    kind := .framework,
    reading := "Recorded as an assumption about how businesses are spread on a scale from 0 (perfect competition) to 1 (monopoly). Taken alone, 'closer to one extreme' holds of every point but the midpoint (closer_to_an_end), so it says almost nothing.",
    prop := True, verdict := .premise,
    note := "The content is in 'much closer than we realize', an empirical claim the book does not measure." },
  { id := "ch03.two-models-not-exhaustive", chapter := .ch 3, section_ := "Lies People Tell",
    text := "(Check.) Are perfect competition and monopoly the only market structures?",
    kind := .framework,
    reading := "Cournot duopoly with the same linear demand: two firms, each at the Nash output (a − c)/(3b).",
    prop := ∀ a b c : ℝ, 0 < b → c < a →
      (∀ q, duoProfit a b c q (duoQ a b c) ≤ duoProfit a b c (duoQ a b c) (duoQ a b c)) ∧
        0 < duoProfit a b c (duoQ a b c) (duoQ a b c) ∧
        duoProfit a b c (duoQ a b c) (duoQ a b c) < profit a b c (monoQ a b c),
    verdict := .proved fun a b c hb hac => duopoly_in_between a b c hb hac,
    note := "No: a duopoly earns positive profit (so it is not perfect competition) with two firms (so it is not monopoly). The book does not claim the two models are exhaustive, only that most firms sit near the ends." },
  -- Monopoly Lies
  { id := "ch03.monopolists-hide", chapter := .ch 3, section_ := "Monopoly Lies",
    text := "Monopolists hide their monopoly to avoid scrutiny, usually by exaggerating the power of their competition.",
    kind := .empirical, reading := "A claim about motives; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch03.search-shares", chapter := .ch 3, section_ := "Monopoly Lies",
    text := "As of May 2014 Google had about 68% of search; Microsoft and Yahoo! had about 19% and 10%.",
    kind := .numeric, reading := "Shares in percent; they must not exceed 100 together.",
    prop := googleSearchShare + microsoftSearchShare + yahooSearchShare ≤ 100,
    verdict := .computed search_shares_fig,
    note := "The three sum to 97%." },
  { id := "ch03.competitors-not-substitutes", chapter := .ch 3, section_ := "Monopoly Lies",
    text := "(Check.) Google 'has not competed in search' since the early 2000s, yet its 'closest competitors' hold 29% of it.",
    kind := .argument,
    reading := "Share and closeness of substitutes are different measures. A model (positions chosen by us, shares from the book) in which rivals hold positive shares while none is a close substitute for Google.",
    prop := search2014.monopoly .google ∧ 0 < engineShare .bing ∧ 0 < engineShare .yahoo,
    verdict := .witnessed rivals_without_substitutes,
    note := "Reconciled: 'not competing' must mean 'facing no close substitute', not 'having no rivals with share'. Whether Bing was in fact a close substitute is an empirical question the book does not test." },
  { id := "ch03.google-a-verb", chapter := .ch 3, section_ := "Monopoly Lies",
    text := "'Google' is an official verb in the Oxford English Dictionary.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch03.ad-markets-nested", chapter := .ch 3, section_ := "Monopoly Lies",
    text := "U.S. search advertising is $17 billion a year, U.S. online advertising $37 billion, all U.S. advertising $150 billion, global advertising $495 billion.",
    kind := .numeric,
    reading := "Each market contains the one before, so the sizes must increase.",
    prop := usSearchAds ≤ usOnlineAds ∧ usOnlineAds ≤ usAds ∧ usAds ≤ globalAds,
    verdict := .computed ad_markets_nested_fig },
  { id := "ch03.us-search-ads-share", chapter := .ch 3, section_ := "Monopoly Lies",
    text := "U.S. search advertising is 3.4% of the global advertising market.",
    kind := .numeric, reading := "17 / 495, rounded to one decimal place in percent.",
    prop := 335 / 10000 ≤ usSearchAds / globalAds ∧ usSearchAds / globalAds < 345 / 10000,
    verdict := .computed us_search_share_fig,
    note := "17 / 495 = 3.43%." },
  { id := "ch03.google-ad-share-ceiling", chapter := .ch 3, section_ := "Monopoly Lies",
    text := "Even if Google completely monopolized U.S. search advertising, it would own just 3.4% of global advertising.",
    kind := .numeric,
    reading := "U.S. search ads ($17bn) over global advertising ($495bn). Also checked: Google's actual search-ad revenue by the chapter's own figures (95% of $50bn) over the same global market.",
    prop := adShareRepaired,
    verdict := .computed adShare_repaired,
    note := "The 3.4% is right. The book offers this framing as an example of a monopoly lie, and its own figures support that: Google already earned about $47.5bn from search ads, about 9.6% of global advertising, nearly three times the hypothetical ceiling. A U.S. numerator over a global denominator is the trick being described, not an error by the author." },
  { id := "ch03.ninety-five-percent", chapter := .ch 3, section_ := "Monopoly Lies",
    text := "95% of Google's revenue comes from search advertising; its other products brought in $2.35 billion in 2012.",
    kind := .numeric,
    reading := "Checked against the chapter's own $50bn revenue: (50 − 2.35) / 50, rounded to the nearest percent.",
    prop := 945 / 1000 ≤ (googleRevenue - googleOther) / googleRevenue ∧
      (googleRevenue - googleOther) / googleRevenue < 955 / 1000,
    verdict := .computed ninety_five_fig,
    note := "95.3%: the two figures agree with each other and with the $50bn." },
  { id := "ch03.consumer-tech-share", chapter := .ch 3, section_ := "Monopoly Lies",
    text := "Consumer tech is a $964 billion market; Google's consumer tech products earn a mere fraction of $2.35 billion, so it owns less than 0.24% of it.",
    kind := .numeric,
    reading := "2.35 / 964 rounds to 0.24%. Exactly, a consumer-tech revenue x gives a share under 0.24% of $964bn when x is under $2.3136bn.",
    prop := (235 / 100000 ≤ googleOther / consumerTech ∧ googleOther / consumerTech < 245 / 100000) ∧
      ∀ x : ℚ, x / consumerTech < 24 / 10000 ↔ x < 23136 / 10000,
    verdict := .computed consumer_tech_fig,
    note := "The bound itself, 2.35 / 964, is 0.244%; 'less than 0.24%' needs the consumer-tech part to be under $2.31bn, about 98% of $2.35bn, which 'a mere fraction' grants." },
  { id := "ch03.union-lowers-share", chapter := .ch 3, section_ := "Monopoly Lies",
    text := "Monopolists disguise their monopoly by framing their market as the union of several large markets (search ∪ phones ∪ wearables ∪ self-driving cars).",
    kind := .argument,
    reading := "Markets are finite sets of disjoint demand segments. Adding segments where the firm's share is lower lowers its overall share (the mediant inequality).",
    prop := ∀ (ι : Type) [DecidableEq ι] (S : Segments ι) (A B : Finset ι), Disjoint A B →
      0 < ∑ i ∈ A, S.size i → 0 < ∑ i ∈ B, S.size i → S.share B ≤ S.share A →
      S.share (A ∪ B) ≤ S.share A,
    verdict := .proved fun _ _ S A B hd hA hB hl => union_lowers_share S A B hd hA hB hl },
  { id := "ch03.share-can-vanish", chapter := .ch 3, section_ := "Monopoly Lies",
    text := "Framed as a tech company or an ad company, Google looks like a small player in a competitive world.",
    kind := .argument,
    reading := "Sales a, market size b; a union adds a segment of size X. For any bound ε > 0 some X brings the share under ε.",
    prop := ∀ a b ε : ℝ, 0 ≤ a → 0 < b → 0 < ε → ∃ X : ℝ, 0 ≤ X ∧ a / (b + X) < ε,
    verdict := .proved fun a b ε ha hb hε => share_vanishes a b ε ha hb hε,
    note := "Together with ch03.dominate-by-definition: market share can be pushed toward 0 by union or up to 100% by intersection. A share means nothing until the relevant market is fixed, and the book's test for that is closeness of substitutes." },
  { id := "ch03.schmidt-testimony", chapter := .ch 3, section_ := "Monopoly Lies",
    text := "In 2011 testimony Eric Schmidt described an extremely competitive landscape with many options for consumers; in plain English, Google is not the monopoly the government is looking for.",
    kind := .empirical, reading := "A quoted statement and the book's gloss on it; recorded as an assumption.",
    prop := True, verdict := .premise },
  -- Competitive Lies
  { id := "ch03.understating-competition", chapter := .ch 3, section_ := "Competitive Lies",
    text := "Non-monopolists claim to be in a league of their own; understating competition is the biggest mistake a startup can make.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch03.intersection-raises-share", chapter := .ch 3, section_ := "Competitive Lies",
    text := "Non-monopolists exaggerate their distinction by defining their market as an intersection (British food ∩ restaurant ∩ Palo Alto; rap star ∩ hackers ∩ sharks).",
    kind := .argument,
    reading := "If all the firm's sales lie in A ∩ B, its share there is at least its share in A.",
    prop := ∀ (ι : Type) [DecidableEq ι] (S : Segments ι) (A B : Finset ι),
      (∀ i ∈ A, 0 ≤ S.size i) → (∀ i ∈ A, i ∉ A ∩ B → S.sales i = 0) →
      0 < ∑ i ∈ A ∩ B, S.size i → 0 ≤ ∑ i ∈ A ∩ B, S.sales i →
      S.share A ≤ S.share (A ∩ B),
    verdict := .proved fun _ _ S A B hs hz hp hn => intersection_raises_share S A B hs hz hp hn },
  { id := "ch03.dominate-by-definition", chapter := .ch 3, section_ := "Competitive Lies",
    text := "The fatal temptation is to describe your market so narrowly that you dominate it by definition.",
    kind := .argument,
    reading := "A 'market' made only of segments the firm itself fills gives a 100% share.",
    prop := ∀ (ι : Type) (S : Segments ι) (M : Finset ι), (∀ i ∈ M, S.sales i = S.size i) →
      0 < ∑ i ∈ M, S.size i → S.share M = 1,
    verdict := .proved fun _ S M h hp => niche_share_one S M h hp },
  { id := "ch03.british-food-market", chapter := .ch 3, section_ := "Competitive Lies",
    text := "A British restaurant in Palo Alto owns its market only if the market is British food; what if it is Palo Alto restaurants, or restaurants in nearby towns too?",
    kind := .argument,
    reading := "Three nested markets with all the restaurant's sales in the smallest. Each widening can only lower its share.",
    prop := ∀ (ι : Type) [DecidableEq ι] (S : Segments ι) (M₁ M₂ M₃ : Finset ι),
      M₁ ⊆ M₂ → M₂ ⊆ M₃ → (∀ i ∈ M₃, 0 ≤ S.size i) → (∀ i ∈ M₃, i ∉ M₁ → S.sales i = 0) →
      0 < ∑ i ∈ M₁, S.size i → 0 ≤ ∑ i ∈ M₁, S.sales i →
      S.share M₃ ≤ S.share M₂ ∧ S.share M₂ ≤ S.share M₁,
    verdict := .proved fun _ _ S M₁ M₂ M₃ h12 h23 hs hz hp hn =>
      nested_shares S M₁ M₂ M₃ h12 h23 hs hz hp hn },
  { id := "ch03.restaurants-fail", chapter := .ch 3, section_ := "Competitive Lies",
    text := "Most new restaurants fail within one or two years, and founders respond with stories about why theirs is different.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch03.unwanted-niche", chapter := .ch 3, section_ := "Competitive Lies",
    text := "Better to ask whether anyone in Palo Alto prefers British food above all else; they may not exist.",
    kind := .argument,
    reading := "Revenue is price times quantity demanded. A model shows a firm can have no close substitute and still have no buyers.",
    prop := ∃ (X : Space Firm3) (demand : Firm3 → ℝ),
      X.monopoly .british ∧ ∀ price : ℝ, price * demand .british = 0,
    verdict := .witnessed alone_but_unwanted,
    note := "Uniqueness is not demand. This matters for ch03.failed-companies-same." },
  { id := "ch03.castro-street-paypal", chapter := .ch 3, section_ := "Competitive Lies",
    text := "In 2001 PayPal was the only email-based payments company in the world; it had fewer staff than the restaurants on Castro Street but was worth more than all of them together.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch03.paypal-narrow-market", chapter := .ch 3, section_ := "Competitive Lies",
    text := "(Check.) 'The only email-based payments company' is itself a narrow, intersection-style market definition, the move the section warns against.",
    kind := .argument,
    reading := "A narrow market is the relevant one when nothing outside it is a close substitute. A model (positions chosen by us) where that holds for PayPal and fails for a new British restaurant.",
    prop := castro.monopoly .paypal ∧ ¬castro.monopoly .british ∧ ¬castro.monopoly .indian,
    verdict := .witnessed castro_facts,
    note := "Reconciled: narrowness is a lie only when close substitutes sit outside the narrow market. The book backs PayPal with a measure that does not depend on the definition (its value against all the restaurants), but it never shows that checks, cards or rival services were not close substitutes." },
  { id := "ch03.trivial-differentiation", chapter := .ch 3, section_ := "Competitive Lies",
    text := "A new South Indian restaurant that counts on trivial differences, such as a better naan recipe, is unlikely to survive.",
    kind := .argument,
    reading := "A trivial difference keeps two products within δ of each other, so each is a close substitute for the other and neither is a monopoly.",
    prop := ∀ (F : Type) (X : Space F) (f g : F), g ≠ f → X.closeSub f g →
      ¬X.monopoly f ∧ ¬X.monopoly g,
    verdict := .proved fun _ X f g hne hc => small_difference X f g hne hc },
  { id := "ch03.screenwriter-mashup", chapter := .ch 3, section_ := "Competitive Lies",
    text := "A film that combines a rap star, hackers and a shark has never been done; like British food in Palo Alto, that may be a good thing.",
    kind := .argument,
    reading := "Novelty as an empty spot on the feature line: no close substitute, but possibly no audience. The model of ch03.unwanted-niche, with the script in place of the restaurant.",
    prop := ∃ (X : Space Firm3) (demand : Firm3 → ℝ),
      X.monopoly .british ∧ ∀ price : ℝ, price * demand .british = 0,
    verdict := .witnessed alone_but_unwanted },
  -- Ruthless People
  { id := "ch03.competitive-wages", chapter := .ch 3, section_ := "Ruthless People",
    text := "A restaurant with low margins can pay only minimum wage and must squeeze out every efficiency.",
    kind := .argument,
    reading := "At zero economic profit and the going wage w₀, any higher wage makes a loss. 'Minimum wage' read as the going wage.",
    prop := ∀ revenue other L w₀ w : ℝ, 0 < L → revenue - other - w₀ * L = 0 → w₀ < w →
      revenue - other - w * L < 0,
    verdict := .proved fun r o L w₀ w hL hz hw => wage_squeeze r o L w₀ w hL hz hw },
  { id := "ch03.loiseau", chapter := .ch 3, section_ := "Ruthless People",
    text := "Bernard Loiseau said he would kill himself if he lost a Michelin star; he kept it, but killed himself in 2003 after a rival guide downgraded him. Competition pushes people toward ruthlessness or death.",
    kind := .empirical,
    reading := "A historical case and the general moral drawn with it; recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "The moral rests on the margin argument above plus one case; the case illustrates it but cannot establish 'death' as a tendency." },
  { id := "ch03.monopoly-latitude", chapter := .ch 3, section_ := "Ruthless People",
    text := "A monopoly has room to care about workers, products and the wider world; money is either important or everything, and only monopolists can think about other things.",
    kind := .argument,
    reading := "Slack: what a firm can spend on aims other than money without a loss. At zero profit and no funding, any such spending makes a loss (money is everything); with positive profit there is room (money is important).",
    prop := (∀ spend : ℝ, 0 < spend → ¬canAfford 0 0 spend) ∧
      (∀ p : ℝ, 0 < p → ∃ spend, 0 < spend ∧ canAfford p 0 spend),
    verdict := .proved slack_facts },
  { id := "ch03.dont-be-evil", chapter := .ch 3, section_ := "Ruthless People",
    text := "Google's motto 'Don't be evil' is partly branding, partly the mark of a business secure enough to take ethics seriously.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch03.only-monopoly-profits", chapter := .ch 3, section_ := "Ruthless People",
    text := "Under perfect competition a business cannot plan for the long term; only monopoly profits let it rise above the daily struggle.",
    kind := .argument,
    reading := "Slack is current profit plus outside funding; investors fund at most the present value of the economic profit they expect. Under perfect competition both are zero.",
    prop := ∀ profitNow futurePV funding spend : ℝ, funding ≤ futurePV → profitNow = 0 →
      futurePV = 0 → 0 < spend → ¬canAfford profitNow funding spend,
    verdict := .proved fun a b c d h1 h2 h3 h4 => only_monopoly_profits a b c d h1 h2 h3 h4,
    note := "Valid with 'monopoly profits' read to include expected ones. A venture-funded startup has slack before it has profit, but only because investors expect monopoly profit later." },
  -- Monopoly Capitalism
  { id := "ch03.static-monopoly-harms", chapter := .ch 3, section_ := "Monopoly Capitalism",
    text := "In a static world monopoly profits come out of customers' wallets; a monopolist is just a rent collector who can raise prices.",
    kind := .argument,
    reading := "Same product, linear demand: compare the monopoly output with the competitive one.",
    prop := ∀ a b c : ℝ, 0 < b → c < a →
      0 < consumerSurplus b (monoQ a b c) ∧
        consumerSurplus b (monoQ a b c) < consumerSurplus b (compQ a b c) ∧
        totalSurplus a b c (monoQ a b c) < totalSurplus a b c (compQ a b c),
    verdict := .proved fun a b c hb hac => static_harm a b c hb hac,
    note := "Buyers keep a quarter of the surplus they would get under competition, and a quarter of the total is lost." },
  { id := "ch03.board-game", chapter := .ch 3, section_ := "Monopoly Capitalism",
    text := "In the board game the board never changes, so all you can do is buy up properties.",
    kind := .argument,
    reading := "Holdings v → v' with a fixed total: if one player gains, another loses.",
    prop := ∀ (n : ℕ) (v v' : Fin n → ℝ), ∑ i, v' i = ∑ i, v i → ∀ j, v j < v' j →
      ∃ k, k ≠ j ∧ v' k < v k,
    verdict := .proved fun _ v v' hs j hj => fixed_board v v' hs j hj },
  { id := "ch03.creative-monopoly-adds", chapter := .ch 3, section_ := "Monopoly Capitalism",
    text := "In a dynamic world creative monopolists add new categories of abundance; they are good for society, even though monopolies deserve their bad reputation in a static world.",
    kind := .argument,
    reading := "For a new product the baseline is that it does not exist (buyer surplus 0). The same monopoly is below competition and above nothing.",
    prop := ∀ a b c : ℝ, 0 < b → c < a →
      0 < consumerSurplus b (monoQ a b c) ∧
        consumerSurplus b (monoQ a b c) < consumerSurplus b (compQ a b c),
    verdict := .proved fun a b c hb hac => ⟨(static_harm a b c hb hac).1, (static_harm a b c hb hac).2.1⟩,
    note := "Reconciled: 'bad' and 'good' use different baselines. Against competitive supply of the same good, monopoly hurts buyers; against the good not existing, it helps them. The dynamic argument needs the counterfactual that, without the monopoly reward, the good would not have been made." },
  { id := "ch03.patents-and-antitrust", chapter := .ch 3, section_ := "Monopoly Capitalism",
    text := "Government creates monopolies with patents while another part of it prosecutes them with antitrust law.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch03.iphone-abundance", chapter := .ch 3, section_ := "Monopoly Capitalism",
    text := "Apple's iPhone profits rewarded creating abundance, not artificial scarcity: customers were glad to pay high prices for a smartphone that works.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch03.monopoly-succession", chapter := .ch 3, section_ := "Monopoly Capitalism",
    text := "Mobile computing led by iOS cut Microsoft's operating system dominance; Microsoft had overtaken IBM's hardware monopoly; AT&T's long telephone monopoly gave way to many cheap providers.",
    kind := .empirical, reading := "Historical claims; recorded as assumptions.",
    prop := True, verdict := .premise },
  { id := "ch03.replacement-argument", chapter := .ch 3, section_ := "Monopoly Capitalism",
    text := "Old monopolies do not strangle innovation: if monopolies held back progress they would be dangerous, but the history of progress is one of better monopolies replacing incumbents.",
    kind := .argument,
    reading := "Progress with the incumbent (p) against without it (q); the incumbent is replaced at T, after which the paths agree. As stated: replacement shows p never fell behind q.",
    prop := replacementShowsNoHoldBack,
    verdict := .repaired replacementShowsNoPermanentStall replacement_refuted replacement_repaired,
    flaw := some .nonSequitur,
    note := "Eventual replacement is compatible with an incumbent slowing progress until it falls: in the counter-model progress is flat for ten periods, then catches up. Replacement shows only that no monopoly stops progress for good ('strangle'). The incentive argument in the next paragraph is separate and unaffected." },
  { id := "ch03.monopoly-incentive", chapter := .ch 3, section_ := "Monopoly Capitalism",
    text := "The promise of years of monopoly profits is a strong incentive to innovate, and the profits pay for long-term research that competing firms cannot afford.",
    kind := .argument,
    reading := "A firm innovates when the profit it expects covers the cost of research. Using the chapter's two models: in competitive long-run equilibrium profit is zero, so no costly research pays; a monopolist under linear demand earns (a − c)²/4b, so research costing up to that pays.",
    prop := ∀ cost : ℝ, 0 < cost →
      (∀ (pr : ℝ → ℝ) (n : ℝ), longRunEq pr n → ¬innovates (pr n) cost) ∧
        ∀ a b c : ℝ, 0 < b → cost ≤ (a - c) ^ 2 / (4 * b) →
          innovates (profit a b c (monoQ a b c)) cost,
    verdict := .proved fun cost hc => incentive cost hc },
  { id := "ch03.durable-but-finite", chapter := .ch 3, section_ := "Monopoly Capitalism",
    text := "(Check.) The incentive argument needs monopolies that last; the replacement argument needs monopolies that end. Can both hold?",
    kind := .argument,
    reading := "A model (numbers chosen by us): monopoly profit 1 a year, discount 0.9, research cost 5. A monopoly that lasts one year does not pay for the research; one that lasts twenty does, and is replaced after.",
    prop := ∃ p δ cost : ℝ, 0 < cost ∧ ¬innovates (pv p δ 1) cost ∧ innovates (pv p δ 20) cost,
    verdict := .witnessed durable_but_finite,
    note := "Reconciled: the two arguments pull in opposite directions on how long monopolies last, and both hold when monopolies last long enough to repay invention but not forever. The book's 'years or even decades' fits; it does not say where the line is." },
  { id := "ch03.economists-copied-physics", chapter := .ch 3, section_ := "Monopoly Capitalism",
    text := "Economists copied their mathematics from 19th-century physics and treat firms as interchangeable atoms; they model equilibrium because it is easy, not because it is the best of business.",
    kind := .empirical, reading := "A historical and methodological claim; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch03.equilibrium-is-death", chapter := .ch 3, section_ := "Monopoly Capitalism",
    text := "In business, equilibrium means stasis and stasis means death; in competitive equilibrium your firm's death will not matter, since another identical firm will take its place.",
    kind := .argument,
    reading := "Read as the next sentence glosses the metaphor: in competitive equilibrium a firm is replaceable. With profit falling as firms enter, the industry's long-run size is unique, so entry undoes any exit. (Read literally, as firms folding at equilibrium, it fails: equilibriumKills_refuted.)",
    prop := equilibriumReplaceable,
    verdict := .proved equilibrium_replaceable,
    note := "Offered as a metaphor, and the next sentence gives its content: in competitive equilibrium any firm can be replaced. That holds in the chapter's entry-exit model." },
  { id := "ch03.creation-far-from-equilibrium", chapter := .ch 3, section_ := "Monopoly Capitalism",
    text := "Every new creation happens far from equilibrium.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch03.monopoly-condition-of-success", chapter := .ch 3, section_ := "Monopoly Capitalism",
    text := "Every business is successful exactly to the extent that it does something others cannot; so monopoly is the condition of every successful business.",
    kind := .argument,
    reading := "'Exactly to the extent': success is a function of uniqueness that is zero when uniqueness is zero. Monopoly read as positive uniqueness.",
    prop := ∀ (F : Type) (success uniq : F → ℝ) (g : ℝ → ℝ), (∀ f, success f = g (uniq f)) →
      g 0 = 0 → (∀ f, 0 ≤ uniq f) → ∀ f, 0 < success f → 0 < uniq f,
    verdict := .proved fun _ s u g he h0 hn f hs => success_needs_uniqueness s u g he h0 hn f hs,
    note := "Valid, but the conclusion restates the premise in the chapter's own vocabulary: monopoly was defined as doing what others cannot. All the content is in the premise, which the book asserts rather than argues." },
  { id := "ch03.happy-companies-different", chapter := .ch 3, section_ := "Monopoly Capitalism",
    text := "All happy companies are different: each earns a monopoly by solving a unique problem.",
    kind := .argument,
    reading := "A monopoly has no close substitute; with δ > 0, two different firms where one is a monopoly cannot sit at the same spot.",
    prop := ∀ (F : Type) (X : Space F), 0 < X.δ → ∀ f g : F, X.monopoly f → g ≠ f →
      X.pos f ≠ X.pos g,
    verdict := .proved fun _ X hδ f g hf hne => monopolies_apart X hδ f g hf hne },
  { id := "ch03.failed-companies-same", chapter := .ch 3, section_ := "Monopoly Capitalism",
    text := "All failed companies are the same: they failed to escape competition.",
    kind := .argument,
    reading := "The chapter's opening gives two conditions for success: create value and capture it by escaping competition. 'Escaping competition' read in the book's sense, a monopoly in a real market, which includes creating value people want. Then every company that does not succeed failed to escape competition. (With escaping read as merely having no close substitute, it fails: failedAllSame_refuted.)",
    prop := failedAllSameRepaired,
    verdict := .proved failedAllSame_repaired,
    note := "In the book's sense, escaping competition means a monopoly in a real market, and a product nobody wants still competes in the wider market. Read that way the claim holds, though mostly by definition." },
  { id := "ch03.tolstoy-inversion", chapter := .ch 3, section_ := "Monopoly Capitalism",
    text := "Tolstoy said all happy families are alike and each unhappy family is unhappy in its own way; business is the opposite.",
    kind := .framework,
    reading := "Tolstoy compares families on one feature, the cause of their happiness or unhappiness. As the opposite on that feature: happy companies would differ in why they are happy.",
    prop := happyDifferInCause,
    verdict := .repaired tolstoyRepaired happyDifferInCause_refuted tolstoy_repaired,
    flaw := some .equivocation, minor := true,
    note := "Minor and rhetorical. Described as 'earned a monopoly' versus 'failed to escape competition', both halves are uniform; the inversion only appears by describing happy firms by their problem and failed firms by their cause." },
  { id := "ch03.consistent", chapter := .ch 3, section_ := "Monopoly Capitalism",
    text := "The premises the chapter's arguments use can all hold at once.",
    kind := .framework,
    reading := "One model: linear demand with a > c; profit falling continuously with entry; the Castro Street product line; airline and Google figures for value created and captured; success as a function of uniqueness; a positive normal return; two happy companies in the Tolstoy model.",
    prop := ∃ w : World, w.premises,
    verdict := .witnessed ⟨theWorld, theWorld_ok⟩ }
]

end

end ZeroToLean.Ch03
