import Mathlib
import ZeroToLean.Core

/-!
# Chapter 5: Last Mover Advantage

Concepts: value as the sum of discounted future cash flows, near-term against far-future value
(the PayPal and LinkedIn figures), durability, the four characteristics of monopoly
(proprietary technology and the 10x rule, network effects, economies of scale, branding),
starting small, scaling up into adjacent markets, "don't disrupt", and last mover against first
mover.
-/

namespace ZeroToLean.Ch05

open Finset

/-! ## Value is discounted future cash flow -/

/-- Present value at discount rate `r` of the cash flows `c 0, …, c (N - 1)`; `c t` arrives at
the end of year `t + 1`. -/
noncomputable def pv (r : ℝ) (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ t ∈ range N, c t / (1 + r) ^ (t + 1)

/-- Lasting longer never lowers value when cash flows are not negative. -/
theorem pv_mono (r : ℝ) (c : ℕ → ℝ) (hr : 0 ≤ r) (hc : ∀ t, 0 ≤ c t) : Monotone (pv r c) := by
  apply monotone_nat_of_le_succ
  intro N
  unfold pv
  rw [sum_range_succ]
  have : 0 ≤ c N / (1 + r) ^ (N + 1) := div_nonneg (hc N) (pow_nonneg (by linarith) _)
  linarith

/-- A dollar later is worth less than a dollar now. -/
theorem later_worth_less (r x : ℝ) (hr : 0 < r) (hx : 0 < x) (t : ℕ) :
    x / (1 + r) ^ (t + 1) < x / (1 + r) ^ t := by
  apply div_lt_div_of_pos_left hx (pow_pos (by linarith) _)
  rw [pow_succ]
  have := pow_pos (show (0 : ℝ) < 1 + r by linarith) t
  nlinarith

/-- A constant cash flow, discounted: closed form of the total over `N` years. -/
theorem pv_const (r c : ℝ) (hr : 0 < r) (N : ℕ) :
    pv r (fun _ => c) N = c / r - c / (r * (1 + r) ^ N) := by
  induction N with
  | zero => simp [pv]
  | succ N ih =>
    unfold pv at ih ⊢
    rw [sum_range_succ, ih]
    have : (1 + r) ≠ 0 := by positivity
    field_simp
    ring

/-- Discounting caps the value of a constant stream at `c / r`, however long it lasts. -/
theorem pv_const_le (r c : ℝ) (hr : 0 < r) (hc : 0 ≤ c) (N : ℕ) : pv r (fun _ => c) N ≤ c / r := by
  rw [pv_const r c hr N]
  have : 0 ≤ c / (r * (1 + r) ^ N) := div_nonneg hc (by positivity)
  linarith

/-- Without discounting, "the sum of all the money it will make" has no bound. -/
theorem undiscounted_unbounded (c : ℝ) (hc : 0 < c) (B : ℝ) : ∃ N : ℕ, B < ∑ _t ∈ range N, c := by
  obtain ⟨N, hN⟩ := exists_nat_gt (B / c)
  refine ⟨N, ?_⟩
  rw [sum_const, card_range, nsmul_eq_mul]
  rw [div_lt_iff₀ hc] at hN
  linarith

/-- Current profit does not fix value: a stream that starts with a loss can be worth more than
one that starts with a profit. -/
theorem profit_now_not_value :
    ∃ cA cB : ℕ → ℝ, 0 < cA 0 ∧ cB 0 < 0 ∧ pv (1 / 10) cA 2 < pv (1 / 10) cB 2 := by
  refine ⟨fun _ => 1, fun t => if t = 0 then -1 else 10, by norm_num, by norm_num, ?_⟩
  simp [pv, sum_range_succ]
  norm_num

/-- No finite run of early results fixes value: two businesses can agree for `k` years and then
differ. -/
theorem prefix_does_not_fix_value (r : ℝ) (hr : 0 < r) (k : ℕ) :
    ∃ c c' : ℕ → ℝ, (∀ t < k, c t = c' t) ∧ pv r c' (k + 1) < pv r c (k + 1) := by
  refine ⟨fun _ => 1, fun t => if t < k then 1 else 0, fun t ht => by simp [ht], ?_⟩
  unfold pv
  rw [sum_range_succ, sum_range_succ]
  have hsum : ∑ t ∈ range k, (if t < k then (1 : ℝ) else 0) / (1 + r) ^ (t + 1)
      = ∑ t ∈ range k, (1 : ℝ) / (1 + r) ^ (t + 1) :=
    sum_congr rfl (fun t ht => by simp [mem_range.mp ht])
  rw [hsum]
  have : 0 < (1 : ℝ) / (1 + r) ^ (k + 1) := by positivity
  simp only [lt_irrefl, ite_false, zero_div, add_zero]
  linarith

/-! ## Near-term and far-future value

A stream whose present value changes by a constant factor `q = (1 + g) / (1 + r)` each year
(growth `g`, discount rate `r`). Year `t` is worth `q ^ t` today. -/

/-- Present value of the first `T` years. -/
noncomputable def head (q : ℝ) (T : ℕ) : ℝ := ∑ t ∈ range T, q ^ t

/-- Present value of the `M` years that come after year `T`. -/
noncomputable def tail (q : ℝ) (T M : ℕ) : ℝ := ∑ t ∈ range M, q ^ (T + t)

/-- The stream after year `T` is the whole stream scaled by `q ^ T`. -/
theorem tail_eq (q : ℝ) (T M : ℕ) : tail q T M = q ^ T * head q M := by
  unfold tail head
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by ring

theorem head_split (q : ℝ) (T M : ℕ) : head q (T + M) = head q T + q ^ T * head q M := by
  rw [← tail_eq]
  unfold head tail
  exact sum_range_add _ _ _

theorem head_mul (q : ℝ) (T : ℕ) : head q T * (1 - q) = 1 - q ^ T := by
  have := geom_sum_mul q T
  unfold head
  linear_combination -this

/-- If `q ^ T < 1/2`, the first `T` years outweigh everything after them. -/
theorem head_beats_tail (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (T : ℕ) (hT : q ^ T < 1 / 2)
    (M : ℕ) : tail q T M < head q T := by
  have hM : 0 ≤ q ^ M := pow_nonneg hq0 M
  have hTn : 0 ≤ q ^ T := pow_nonneg hq0 T
  have hpos : 0 < 1 - q := by linarith
  rw [tail_eq]
  have : q ^ T * head q M * (1 - q) < head q T * (1 - q) := by
    rw [mul_assoc, head_mul, head_mul]
    nlinarith [mul_nonneg hTn hM]
  exact lt_of_mul_lt_mul_right this hpos.le

/-- If `q ^ T > 1/2`, the years after `T` eventually outweigh the first `T`. -/
theorem tail_beats_head (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (T : ℕ) (hT : 1 / 2 < q ^ T) :
    ∃ M, head q T < tail q T M := by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show 0 < 2 * q ^ T - 1 by linarith) hq1
  refine ⟨M, ?_⟩
  have hpos : 0 < 1 - q := by linarith
  have hTle : q ^ T ≤ 1 := pow_le_one₀ hq0 hq1.le
  have hMn : 0 ≤ q ^ M := pow_nonneg hq0 M
  rw [tail_eq]
  have : head q T * (1 - q) < q ^ T * head q M * (1 - q) := by
    rw [mul_assoc, head_mul, head_mul]
    nlinarith [mul_le_mul_of_nonneg_right hTle hMn]
  exact lt_of_mul_lt_mul_right this hpos.le

/-- 100% growth forever, at any discount rate below 100%, gives a value with no bound. -/
theorem doubling_forever_unbounded (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (B : ℝ) :
    ∃ N : ℕ, B < ∑ t ∈ range N, (2 : ℝ) ^ t / (1 + r) ^ t := by
  obtain ⟨N, hN⟩ := exists_nat_gt B
  refine ⟨N, lt_of_lt_of_le hN ?_⟩
  have h : ∀ t ∈ range N, (1 : ℝ) ≤ (2 : ℝ) ^ t / (1 + r) ^ t := by
    intro t _
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith) t
  calc (N : ℝ) = ∑ _t ∈ range N, (1 : ℝ) := by simp
    _ ≤ _ := sum_le_sum h

/-- A lower discount rate raises `q`, so a larger share of value lies far out. -/
theorem lower_rate_moves_value_out (g r r' : ℝ) (hg : 0 < 1 + g) (hr' : 0 < 1 + r') (hrr : r' < r)
    (k : ℕ) (hk : k ≠ 0) : ((1 + g) / (1 + r)) ^ k < ((1 + g) / (1 + r')) ^ k := by
  apply pow_lt_pow_left₀ _ (div_pos hg (by linarith)).le hk
  exact div_lt_div_of_pos_left hg hr' (by linarith)

/-! ## Characteristics of monopoly -/

/-- A firm scored on the four characteristics, on whether the advantages are real (substance) or
only copied on the surface, and on whether it is in fact a monopoly. -/
structure Firm where
  tech : Bool
  network : Bool
  scale : Bool
  brand : Bool
  substance : Bool
  monopoly : Bool
  deriving DecidableEq

def Firm.hasSome (f : Firm) : Bool := f.tech || f.network || f.scale || f.brand

/-- Read literally, "define" (monopoly exactly when some combination is present) clashes with
"not a list of boxes to check" (some firm has the boxes but no monopoly). -/
theorem define_vs_no_shortcut (S : List Firm) :
    ¬((∀ f ∈ S, f.monopoly = f.hasSome) ∧ (∃ f ∈ S, f.hasSome = true ∧ f.monopoly = false)) := by
  rintro ⟨h1, f, hf, h2, h3⟩
  have := h1 f hf
  rw [h2, h3] at this
  exact Bool.false_ne_true this

def fullMoat : Firm := ⟨true, true, true, true, true, true⟩
def surfaceOnly : Firm := ⟨false, false, false, true, false, false⟩

/-- The fair reading: the characteristics are usually present in monopolies, but only real ones
count, so having the labels is not enough. -/
theorem four_reconciled :
    (∀ f ∈ [fullMoat, surfaceOnly], f.monopoly = (f.hasSome && f.substance)) ∧
    (∀ f ∈ [fullMoat, surfaceOnly], f.monopoly = true → f.hasSome = true) ∧
    (∃ f ∈ [fullMoat, surfaceOnly], f.hasSome = true ∧ f.monopoly = false) := by
  decide

/-! ## Proprietary technology and the 10x rule -/

/-- `new` is at least 10 times better than `old` on the dimension scored by `s`. -/
def tenX {P : Type} (s : P → ℝ) (new old : P) : Prop := 0 < s old ∧ 10 * s old ≤ s new

/-- If any dimension may be chosen after the fact, every product that differs from its rival is
10x better on some dimension. -/
theorem tenX_vacuous {P : Type} (new old : P) (hne : new ≠ old) : ∃ s : P → ℝ, tenX s new old := by
  classical
  refine ⟨fun p => if p = new then 10 else 1, ?_⟩
  unfold tenX
  simp [hne.symm]

/-- As stated ("some important dimension", not fixed in advance): the 10x test can rule out some
product that differs from its closest substitute. -/
def tenXHasBite : Prop :=
  ∃ (P : Type) (new old : P), new ≠ old ∧ ∀ s : P → ℝ, ¬tenX s new old

theorem tenX_no_bite : ¬tenXHasBite := by
  rintro ⟨P, new, old, hne, h⟩
  obtain ⟨s, hs⟩ := tenX_vacuous new old hne
  exact h s hs

/-- With the dimension fixed and measured in advance, the test can fail. -/
def tenXFixedHasBite : Prop :=
  ∃ (P : Type) (s : P → ℝ) (new old : P), new ≠ old ∧ ¬tenX s new old

theorem tenX_fixed_bites : tenXFixedHasBite := by
  refine ⟨Bool, fun b => if b then 2 else 1, true, false, by decide, ?_⟩
  unfold tenX
  norm_num

/-- Something valuable where there was nothing: the improvement ratio exceeds any bound as the
old value goes to zero. -/
theorem from_nothing_unbounded (v M : ℝ) (hv : 0 < v) :
    ∃ δ > 0, ∀ b, 0 < b → b < δ → M < v / b := by
  refine ⟨v / (|M| + 1), by positivity, fun b hb hbδ => ?_⟩
  rw [lt_div_iff₀ hb]
  rw [lt_div_iff₀ (by positivity)] at hbδ
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self M) hb.le, abs_nonneg M]

/-- New but worthless: if the new product's value is zero, there is no unbounded improvement. -/
theorem nothing_from_nothing (v : ℝ) (hv : v = 0) :
    ¬∃ δ > 0, ∀ b, 0 < b → b < δ → 1 < v / b := by
  rintro ⟨δ, hδ, h⟩
  have := h (δ / 2) (by positivity) (by linarith)
  rw [hv, zero_div] at this
  linarith

/-! ## Network effects -/

/-- One prospective user per period joins if the product's value at the current size beats the
cost of joining. -/
noncomputable def joinStep (v : ℕ → ℝ) (cost : ℝ) (n : ℕ) : ℕ := if cost < v n then n + 1 else n

/-- A network that is not worth joining at its starting size never grows. -/
theorem stuck_if_no_early_value (v : ℕ → ℝ) (cost : ℝ) (n₀ : ℕ) (h : v n₀ ≤ cost) (t : ℕ) :
    (joinStep v cost)^[t] n₀ = n₀ :=
  Function.iterate_fixed (by simp [joinStep, not_lt.mpr h]) t

/-- Value of a network to a member of a community of size `m` when `k` of them have joined,
if what matters is the share of one's own community on it. -/
noncomputable def localValue (k m : ℝ) : ℝ := k / m

/-- Value if what matters is the absolute number of users, wherever they are. -/
def globalValue (k _m : ℝ) : ℝ := k

/-- As stated: for any network effect, a smaller market makes a small network worth joining
where a larger one would not. -/
def networkStartSmallAsStated : Prop :=
  ∀ val : ℝ → ℝ → ℝ, (∀ m, Monotone fun k => val k m) →
    ∃ k cost m m', 0 < m ∧ m < m' ∧ cost < val k m ∧ val k m' ≤ cost

theorem networkStartSmall_refuted : ¬networkStartSmallAsStated := by
  intro h
  obtain ⟨k, cost, m, m', _, _, h1, h2⟩ := h globalValue (fun _ => monotone_id)
  simp only [globalValue] at h1 h2
  linarith

/-- With the missing premise (value depends on the share of one's own community), a small,
dense market is where a small network is worth joining. -/
def networkStartSmallIfLocal : Prop :=
  (∀ k m m' : ℝ, 0 < k → 0 < m → m < m' → localValue k m' < localValue k m) ∧
  ∃ k cost m m' : ℝ, 0 < m ∧ m < m' ∧ cost < localValue k m ∧ localValue k m' ≤ cost

theorem networkStartSmall_repaired : networkStartSmallIfLocal := by
  refine ⟨fun k m m' hk hm hmm' => div_lt_div_of_pos_left hk hm hmm', 10, 1 / 4, 20, 1000, ?_⟩
  unfold localValue
  norm_num

/-! ## Economies of scale -/

/-- Average cost per unit with fixed cost `F`, marginal cost `m`, quantity `q`. -/
noncomputable def avgCost (F m q : ℝ) : ℝ := F / q + m

theorem avgCost_strictAnti (F m : ℝ) (hF : 0 < F) : StrictAntiOn (avgCost F m) (Set.Ioi 0) := by
  intro a ha b _ hab
  unfold avgCost
  have := div_lt_div_of_pos_left hF (Set.mem_Ioi.mp ha) hab
  linarith

/-- Growing from `q1` to `q2` cuts average cost by at most the factor `q2 / q1`. -/
theorem scale_advantage (F m q1 q2 : ℝ) (hF : 0 < F) (hm : 0 ≤ m) (h1 : 0 < q1) (h12 : q1 ≤ q2) :
    avgCost F m q1 / avgCost F m q2 ≤ q2 / q1 := by
  have h2 : 0 < q2 := lt_of_lt_of_le h1 h12
  unfold avgCost
  rw [div_le_div_iff₀ (by positivity) h1]
  have e1 : (F / q1 + m) * q1 = F + m * q1 := by field_simp
  have e2 : q2 * (F / q2 + m) = F + m * q2 := by field_simp
  rw [e1, e2]
  nlinarith

/-- With zero marginal cost the full factor is reached. -/
theorem scale_advantage_zero_marginal (F q1 q2 : ℝ) (hF : 0 < F) (h1 : 0 < q1) (h2 : 0 < q2) :
    avgCost F 0 q1 / avgCost F 0 q2 = q2 / q1 := by
  unfold avgCost
  simp only [add_zero]
  field_simp

/-- A service business: each customer needs instructor time costing `m`, so margin stays below
`(p - m) / p` however large it gets. -/
theorem service_margin_cap (p F m q : ℝ) (hp : 0 < p) (hF : 0 ≤ F) (hq : 0 < q) :
    (p - avgCost F m q) / p ≤ (p - m) / p := by
  apply div_le_div_of_nonneg_right _ hp.le
  unfold avgCost
  have := div_nonneg hF hq.le
  linarith

/-! ## Branding -/

/-- The book's sense of monopoly (Chapter 3): no other firm is a close substitute. -/
def marketMonopoly {F : Type} (closeSub : F → F → Prop) (f : F) : Prop :=
  ∀ g, g ≠ f → ¬closeSub g f

/-- A rival is a close substitute unless the brand is strong enough (strength at least `θ`).
Then a brand gives a monopoly exactly when it is that strong. -/
def strongBrandMonopoly : Prop :=
  ∀ (F : Type) (strength : F → ℝ) (θ : ℝ) (f : F), (∃ g, g ≠ f) →
    (marketMonopoly (fun _ h => strength h < θ) f ↔ θ ≤ strength f)

theorem strongBrandMonopoly_holds : strongBrandMonopoly := by
  intro F strength θ f ⟨g, hg⟩
  unfold marketMonopoly
  constructor
  · intro h
    by_contra hc
    exact h g hg (not_le.mp hc)
  · intro hθ g _ hlt
    linarith

/-- Brand as a multiplier on substance. -/
def brandValue (brand substance : ℝ) : ℝ := brand * substance

theorem brand_needs_substance :
    (∀ b : ℝ, brandValue b 0 = 0) ∧
    (∀ b b' s : ℝ, 0 < s → b < b' → brandValue b s < brandValue b' s) := by
  refine ⟨fun b => by simp [brandValue], fun b b' s hs hbb => ?_⟩
  unfold brandValue
  nlinarith

/-! ## Start small and monopolize -/

/-- The syllogism as written. `s t` is the firm's size, `M t` its market's size and `mono t`
says it is a monopoly at time `t`. Premises: small at the start; a monopoly holds a share of at
least `θ`. Conclusion: the starting market is small (at most `ε / θ`). -/
def startSmallAsStated : Prop :=
  ∀ (s M : ℕ → ℝ) (mono : ℕ → Prop) (ε θ : ℝ), 0 < θ → (∀ t, 0 < M t) →
    s 0 ≤ ε → (∃ t, mono t) → (∀ t, mono t → θ ≤ s t / M t) → M 0 ≤ ε / θ

/-- A firm that is small in a large market and dominates it only later. -/
theorem startSmall_refuted : ¬startSmallAsStated := by
  intro h
  have := h (fun t => if t = 0 then 1 else 100) (fun _ => 100) (fun t => t = 1) 1 (1 / 2)
    (by norm_num) (fun _ => by norm_num) (by norm_num) ⟨1, rfl⟩
    (by intro t ht; subst ht; norm_num)
  norm_num at this

/-- With the premise in the heading ("monopolize" the first market): a small firm that
dominates its market from the start must be in a small market. -/
def startSmallIfMonopolizeFirst : Prop :=
  ∀ (s₀ M₀ ε θ : ℝ), 0 < θ → 0 < M₀ → s₀ ≤ ε → θ ≤ s₀ / M₀ → M₀ ≤ ε / θ

theorem startSmall_repaired : startSmallIfMonopolizeFirst := by
  intro s₀ M₀ ε θ hθ hM hs h
  rw [le_div_iff₀ hM] at h
  rw [le_div_iff₀ hθ]
  nlinarith

/-- A target market, with thresholds of our choosing for "small" and "few competitors". -/
structure TargetMarket where
  size : ℕ
  concentrated : Bool
  competitors : ℕ

def TargetMarket.perfect (m : TargetMarket) : Bool :=
  decide (m.size ≤ 10000) && m.concentrated && decide (m.competitors ≤ 1)

/-- Two sellers of the same good split the market at a common price `p`; one that undercuts takes
all of it. At any common price above cost `c`, a small undercut pays more than the half share. -/
theorem undercut_pays (c p Q : ℝ) (hQ : 0 < Q) (hcp : c < p) :
    ∃ p', c < p' ∧ p' < p ∧ (p - c) * Q / 2 < (p' - c) * Q := by
  refine ⟨c + 3 * (p - c) / 4, by linarith, by linarith, ?_⟩
  nlinarith [mul_pos (sub_pos.mpr hcp) hQ]

/-! ## Scaling up -/

/-- Moving from a market of size `Mo` to one of size `Mn`, a share `s` of the old market is a
share `s * Mo / Mn` of the new. A small step keeps it near `s`; a big jump dilutes it. -/
theorem step_share (s Mo Mn δ ε : ℝ) (hs : 0 ≤ s) (hMn : 0 < Mn) :
    ((1 - δ) * Mn ≤ Mo → s * (1 - δ) ≤ s * Mo / Mn) ∧ (Mo ≤ ε * Mn → s * Mo / Mn ≤ s * ε) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [le_div_iff₀ hMn]; nlinarith [mul_le_mul_of_nonneg_left h hs]
  · rw [div_le_iff₀ hMn]; nlinarith [mul_le_mul_of_nonneg_left h hs]

/-- Amazon's options as stated: once in a market, revenue `s * S + O` (share `s` of book market
`S`, other categories `O`) can only grow if the book market grows or other categories are added. -/
def twoOptionsAsStated : Prop :=
  ∀ s s' S S' O O' : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ s' → s' ≤ 1 → 0 ≤ S → 0 ≤ S' →
    s * S + O < s' * S' + O' → S < S' ∨ O < O'

theorem twoOptions_refuted : ¬twoOptionsAsStated := by
  intro h
  have := h (1 / 2) 1 1 1 0 0 (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at this

/-- With the missing premise (the firm already holds its whole market, `s = 1`), the two
options are the only ones. -/
def twoOptionsIfSaturated : Prop :=
  ∀ s' S S' O O' : ℝ, 0 ≤ s' → s' ≤ 1 → 0 ≤ S' →
    1 * S + O < s' * S' + O' → S < S' ∨ O < O'

theorem twoOptions_repaired : twoOptionsIfSaturated := by
  intro s' S S' O O' hs0 hs1 hS' h
  by_contra hc
  obtain ⟨h1, h2⟩ := not_or.mp hc
  have h1 := not_lt.mp h1
  have h2 := not_lt.mp h2
  nlinarith [mul_le_of_le_one_left hS' hs1]

/-! ## Don't disrupt -/

/-- Disruption in the original sense: an entrant that improves faster eventually overtakes. -/
theorem entrant_overtakes (e₀ i₀ a b : ℝ) (hab : b < a) : ∃ t : ℕ, i₀ + b * t < e₀ + a * t := by
  obtain ⟨t, ht⟩ := exists_nat_gt ((i₀ - e₀) / (a - b))
  refine ⟨t, ?_⟩
  rw [div_lt_iff₀ (by linarith)] at ht
  nlinarith

/-! ## Chapter model -/

def consistentModel : Prop :=
  ∃ (qOld qTech qPP V s₀ M₀ θ cost : ℝ),
    (0 ≤ qOld ∧ qOld < 1 ∧ qOld ^ 10 < 1 / 2) ∧
    (0 ≤ qTech ∧ qTech < 1 ∧ 1 / 2 < qTech ^ 10) ∧
    (74 / 100 < qPP ^ 10 ∧ qPP ^ 10 < 76 / 100) ∧
    (0 < V ∧ 12 * V < 24) ∧
    (0 < θ ∧ 0 < M₀ ∧ θ ≤ s₀ / M₀) ∧
    (cost < localValue 10 20 ∧ localValue 10 1000 ≤ cost) ∧
    avgCost 1 0 2 < avgCost 1 0 1 ∧
    brandValue 5 0 = 0 ∧ brandValue 1 1 < brandValue 2 1 ∧
    (10 : ℝ) ≤ 7 / (1 / 100)

theorem consistent_holds : consistentModel := by
  refine ⟨10 / 11, 23 / 24, 575 / 592, 19 / 10, 1, 2, 1 / 2, 1 / 4, ?_⟩
  norm_num [localValue, avgCost, brandValue]

/-! ## The ledger -/

open ZeroToLean in
def ledger : List Claim := [
  -- Last Mover Advantage (opening)
  { id := "ch05.monopoly-must-endure", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "Escaping competition gives a monopoly, but even a monopoly is a great business only if it lasts.",
    kind := .argument,
    reading := "Value is the discounted sum of cash flows; lasting longer means summing over more years. With cash flows that are not negative, value never falls as the horizon grows.",
    prop := ∀ (r : ℝ) (c : ℕ → ℝ), 0 ≤ r → (∀ t, 0 ≤ c t) → Monotone (pv r c),
    verdict := .proved fun r c hr hc => pv_mono r c hr hc },
  { id := "ch05.nyt-twitter-figures", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "At its 2013 IPO Twitter was valued at $24 billion, more than 12 times the New York Times's market value, though the Times earned $133 million in 2012.",
    kind := .numeric,
    reading := "Figures in billions. 'More than 12 times' bounds the Times's value V below $2 billion, which caps its price at about 15 times its 2012 earnings.",
    prop := ∀ V : ℚ, 0 < V → 12 * V < 24 → V < 2 ∧ V / (133 / 1000) < 1504 / 100,
    verdict := .computed fun V _ h => ⟨by linarith, by rw [div_lt_iff₀ (by norm_num)]; linarith⟩ },
  { id := "ch05.profit-vs-value", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "The Times made money and Twitter lost money, yet Twitter was worth far more; the answer is future cash flow.",
    kind := .argument,
    reading := "The apparent paradox: a profitable firm worth less than a loss-making one. Reconciled by a model (our cash flows, 10% discount rate) in which the loss-maker's later cash flows are larger.",
    prop := ∃ cA cB : ℕ → ℝ, 0 < cA 0 ∧ cB 0 < 0 ∧ pv (1 / 10) cA 2 < pv (1 / 10) cB 2,
    verdict := .witnessed profit_now_not_value,
    note := "Looks contradictory, but is not: value depends on the whole stream, so current profit and value can rank two firms in opposite orders." },
  { id := "ch05.twitter-decade", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "Investors expect Twitter to capture monopoly profits over the next decade, while newspapers' monopoly days are over.",
    kind := .empirical, reading := "A report of investor expectations; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch05.value-is-dcf", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "A business is worth the sum of all the money it will make, discounted to the present because money now is worth more than money later.",
    kind := .definition,
    reading := "Three parts: a dollar later is worth less at any positive rate; with discounting, a constant stream has a finite value c/r; without it, the sum has no bound.",
    prop := (∀ r x : ℝ, 0 < r → 0 < x → ∀ t : ℕ, x / (1 + r) ^ (t + 1) < x / (1 + r) ^ t) ∧
      (∀ r c : ℝ, 0 < r → 0 ≤ c → ∀ N, pv r (fun _ => c) N ≤ c / r) ∧
      (∀ c : ℝ, 0 < c → ∀ B : ℝ, ∃ N : ℕ, B < ∑ _t ∈ range N, c),
    verdict := .proved ⟨later_worth_less, fun r c hr hc N => pv_const_le r c hr hc N,
      undiscounted_unbounded⟩,
    note := "The first sentence alone (an undiscounted sum) would make any lasting business worth an unbounded amount; the book's own parenthesis supplies the discounting that fixes it." },
  { id := "ch05.low-growth-near-term", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "Most of the value of a low-growth business lies in the near term.",
    kind := .argument,
    reading := "'Near term' = the first 10 years; 'low growth' = cash flows flat or shrinking. With present-value factor q per year, the first T years outweigh all later years whenever q^T < 1/2. Flat cash flows at a 10% rate give q^10 ≈ 0.39; at 5% they give ≈ 0.61.",
    prop := (∀ q : ℝ, 0 ≤ q → q < 1 → ∀ T : ℕ, q ^ T < 1 / 2 → ∀ M, tail q T M < head q T) ∧
      (10 / 11 : ℝ) ^ 10 < 1 / 2 ∧ (1 / 2 : ℝ) < (20 / 21) ^ 10,
    verdict := .proved ⟨fun q h0 h1 T hT M => head_beats_tail q h0 h1 T hT M, by norm_num, by norm_num⟩,
    note := "Holds when cash flows shrink or the discount rate is high. For flat cash flows it needs a rate above about 7%; at 5% most of a flat stream's value lies after year 10." },
  { id := "ch05.old-economy-five-six-years", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "An Old Economy business like a newspaper might hold its value if it can keep its current cash flows for five or six years.",
    kind := .numeric,
    reading := "Test against the Times figures, reading 'more than 12 times' as 12 to 13 times (V between 24/13 and 2 billion) and earnings as a stand-in for cash flow. Then the Times traded at about 14 to 15 years of 2012 earnings, and six years of earnings ($0.8 billion) fall short of V.",
    prop := ∀ V : ℚ, 24 / 13 ≤ V → 138 / 10 ≤ V / (133 / 1000) ∧ 6 * (133 / 1000) < V,
    verdict := .computed fun V h => ⟨by rw [le_div_iff₀ (by norm_num)]; linarith, by linarith⟩,
    note := "Not counted as a flaw: 'might hold its value' is a hedged remark about a kind of business, and earnings are not cash flow. But the Times's own price implied cash flows lasting well beyond five or six years." },
  { id := "ch05.competed-away", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "Any firm with close substitutes sees its profits competed away; nightclubs and restaurants are extreme cases.",
    kind := .empirical, reading := "Recorded as an assumption (it restates Chapter 3's account of competition).",
    prop := True, verdict := .premise },
  { id := "ch05.tech-far-future", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "Technology companies often lose money at first, and most of their value comes 10 to 15 or more years out.",
    kind := .argument,
    reading := "With present-value factor q, the years after T eventually outweigh the first T whenever q^T > 1/2. Example: 15% growth at a 20% discount rate gives q = 23/24 and q^15 ≈ 0.53. Early losses (not modelled) push value further out still.",
    prop := (∀ q : ℝ, 0 ≤ q → q < 1 → ∀ T : ℕ, 1 / 2 < q ^ T → ∃ M, head q T < tail q T M) ∧
      (1 / 2 : ℝ) < (23 / 24) ^ 15,
    verdict := .proved ⟨fun q h0 h1 T hT => tail_beats_head q h0 h1 T hT, by norm_num⟩,
    note := "Needs growth close to the discount rate for a long time: q above about 0.955 for the 15-year version." },
  { id := "ch05.paypal-75pct", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "In March 2001 the author's projection put 75% of PayPal's present value in profits from 2011 on.",
    kind := .numeric,
    reading := "The text gives no discount rate or profit path, only 100% revenue growth at the time, so the 75% cannot be recomputed from the book. Hidden premise found: in a steady model the stream after year T is the whole stream scaled by q^T, so the far share tends to q^10. A model reproduces the figure: 75% needs q ≈ 0.972, for example 15% long-run growth discounted at 18.4% (q = 575/592, q^10 ≈ 0.747; our inputs).",
    prop := (∀ (q : ℝ) (T M : ℕ), head q (T + M) = head q T + q ^ T * head q M) ∧
      ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ 74 / 100 < q ^ 10 ∧ q ^ 10 < 76 / 100,
    verdict := .witnessed ⟨head_split, 575 / 592, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    note := "The figure can be reproduced, but only by assuming present-value cash flows shrink less than 3% a year for decades; the book states none of these inputs." },
  { id := "ch05.paypal-growth-cannot-last", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "PayPal's revenues were growing 100% a year when the projection was made.",
    kind := .argument,
    reading := "If 100% growth lasted forever, value at any discount rate below 100% would have no bound, so no finite share could be computed. The projection must have assumed growth slowing below the discount rate.",
    prop := ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ B : ℝ, ∃ N : ℕ, B < ∑ t ∈ range N, (2 : ℝ) ^ t / (1 + r) ^ t,
    verdict := .proved fun r h0 h1 B => doubling_forever_unbounded r h0 h1 B,
    note := "Records a hidden premise of the 75% figure: the projection assumed growth would fall." },
  { id := "ch05.paypal-27-months", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "In March 2001 PayPal had been in business for only 27 months, and the projection counted profits from 2011 on.",
    kind := .numeric,
    reading := "Months counted from January of year 0 (January = 0). March 2001 minus 27 months is December 1998; 2011 is ten years after 2001.",
    prop := (2001 * 12 + 2 : ℕ) - 27 = 1998 * 12 + 11 ∧ (2011 : ℕ) - 2001 = 10,
    verdict := .computed (by norm_num),
    note := "Agrees with Chapter 4, which dates Confinity's start to 1998." },
  { id := "ch05.paypal-underestimate", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "The 75% projection was an underestimate: PayPal still grows about 15% a year, discount rates are lower, and most of its value now appears to come from 2020 on.",
    kind := .argument,
    reading := "A lower discount rate raises q and so the share of value lying far out. 2020 is six years after 2014: with 15% growth, most value lies after year 6 for any discount rate up to about 29% (q = 115/128 gives q^6 ≈ 0.53).",
    prop := (∀ g r r' : ℝ, 0 < 1 + g → 0 < 1 + r' → r' < r → ∀ k : ℕ, k ≠ 0 →
        ((1 + g) / (1 + r)) ^ k < ((1 + g) / (1 + r')) ^ k) ∧ (1 / 2 : ℝ) < (115 / 128) ^ 6,
    verdict := .proved ⟨fun g r r' hg hr' hrr k hk => lower_rate_moves_value_out g r r' hg hr' hrr k hk,
      by norm_num⟩ },
  { id := "ch05.linkedin-multiples", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "In early 2014 LinkedIn was worth $24.5 billion with under $1 billion in revenue and $21.6 million in net income for 2012.",
    kind := .numeric,
    reading := "Figures in millions. The price is about 1,134 times 2012 net income, and more than 24.5 times any revenue under $1 billion. The text pairs a 2014 price with 2012 results.",
    prop := (1134 : ℚ) < 24500 / (216 / 10) ∧ (24500 : ℚ) / (216 / 10) < 1135 ∧
      ∀ rev : ℚ, 0 < rev → rev < 1000 → 245 / 10 < 24500 / rev,
    verdict := .computed ⟨by norm_num, by norm_num, fun rev h0 h1 => by rw [lt_div_iff₀ h0]; linarith⟩ },
  { id := "ch05.linkedin-makes-sense", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "LinkedIn's valuation makes sense once you consider its projected future cash flows.",
    kind := .argument,
    reading := "Hidden premise found, with inputs of our choosing (the book gives none): earnings growing 65% a year for 10 years, discounted at 10%, then valued at 20 times earnings, give a present value of about $24.9 billion (21.6 × 1.5^10 × 20, in millions), counting only the terminal value. This shows the valuation can be reproduced, not that the projection is right.",
    prop := ∃ G r m : ℚ, G = 65 / 100 ∧ r = 1 / 10 ∧ m = 20 ∧
      24500 ≤ 216 / 10 * ((1 + G) / (1 + r)) ^ 10 * m,
    verdict := .witnessed ⟨_, _, _, rfl, rfl, rfl, by norm_num⟩,
    note := "The claim is coherent, but it needs roughly 65% annual earnings growth for a decade; the book does not say what projection it has in mind." },
  { id := "ch05.durability-hard-to-measure", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "Growth is easy to measure but durability is not; you can hit weekly, monthly and quarterly targets and still miss what threatens the business.",
    kind := .argument,
    reading := "Short-term metrics see only the first k years. Two businesses can agree for k years and then differ, so those years do not fix value.",
    prop := ∀ k : ℕ, ∃ c c' : ℕ → ℝ, (∀ t < k, c t = c' t) ∧ pv (1 / 10) c' (k + 1) < pv (1 / 10) c (k + 1),
    verdict := .proved fun k => prefix_does_not_fix_value (1 / 10) (by norm_num) k },
  { id := "ch05.zynga-groupon", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "Fast early growth at Zynga and Groupon hid long-term problems: a steady stream of hit games, and getting merchants to come back.",
    kind := .empirical, reading := "Historical examples; recorded as given.",
    prop := True, verdict := .premise },
  { id := "ch05.decade-question", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "The key question is whether the business will still be around a decade from now.",
    kind := .normative,
    reading := "If most value lies after year 10 (q^10 > 1/2), a business that stops at year 10 keeps less than half of what it would be worth if it lasted.",
    prop := ∀ q : ℝ, 0 ≤ q → q < 1 → 1 / 2 < q ^ 10 → ∃ M, head q 10 < (head q 10 + tail q 10 M) / 2,
    verdict := .proved fun q h0 h1 h => by
      obtain ⟨M, hM⟩ := tail_beats_head q h0 h1 10 h
      exact ⟨M, by linarith⟩ },
  { id := "ch05.numbers-alone", chapter := .ch 5, section_ := "Last Mover Advantage",
    text := "Numbers alone will not tell you whether a business will last; you must think about its qualitative characteristics.",
    kind := .normative, reading := "Advice; recorded as an assumption.",
    prop := True, verdict := .premise },
  -- Characteristics of Monopoly
  { id := "ch05.four-characteristics", chapter := .ch 5, section_ := "Characteristics of Monopoly",
    text := "Monopolies usually share some mix of proprietary technology, network effects, economies of scale and branding; the list is not boxes to check, and later the four 'in some combination define a monopoly'.",
    kind := .framework,
    reading := "Literal: 'define' as an exact test clashes with 'not boxes to check' (some firm has the boxes but no monopoly). Fair reading: the four are usually present in monopolies, but only real ones count, so labels alone do not suffice. A two-firm model (a full moat, and a copied brand with no substance) satisfies the fair reading.",
    prop := (∀ S : List Firm, ¬((∀ f ∈ S, f.monopoly = f.hasSome) ∧
        (∃ f ∈ S, f.hasSome = true ∧ f.monopoly = false))) ∧
      ∃ S : List Firm, (∀ f ∈ S, f.monopoly = (f.hasSome && f.substance)) ∧
        (∀ f ∈ S, f.monopoly = true → f.hasSome = true) ∧
        (∃ f ∈ S, f.hasSome = true ∧ f.monopoly = false),
    verdict := .witnessed ⟨define_vs_no_shortcut, _, four_reconciled⟩,
    note := "Read 'define' loosely ('make up'), and the statements agree: the Branding section itself shows that copied surface features do not make a monopoly." },
  -- Proprietary Technology
  { id := "ch05.proprietary-tech", chapter := .ch 5, section_ := "Proprietary Technology",
    text := "Proprietary technology is the most substantive advantage, because it makes a product hard or impossible to copy; Google's search is the example.",
    kind := .empirical, reading := "Recorded as an assumption, with the Google example as given.",
    prop := True, verdict := .premise },
  { id := "ch05.ten-x-rule", chapter := .ch 5, section_ := "Proprietary Technology",
    text := "Rule of thumb: proprietary technology must be at least 10 times better than its closest substitute in some important dimension to give a real monopoly.",
    kind := .framework,
    reading := "Literal: the dimension may be any one, chosen after the fact (the iPad case uses one the book calls hard to measure). Then every product that differs from its rival is 10x better on some dimension, and the rule rules nothing out.",
    prop := tenXHasBite,
    verdict := .repaired tenXFixedHasBite tenX_no_bite tenX_fixed_bites,
    flaw := some .unfalsifiable, minor := true,
    note := "Minor. 'Some important dimension' leaves room to pick the dimension after the fact, as the iPad case shows. When the dimension is named and measured in advance, as with PayPal and Amazon, the rule can fail." },
  { id := "ch05.less-than-10x", chapter := .ch 5, section_ := "Proprietary Technology",
    text := "Anything less than an order of magnitude better will probably be seen as a marginal improvement and be hard to sell, especially in a crowded market.",
    kind := .empirical, reading := "Recorded as an assumption about how buyers perceive improvements.",
    prop := True, verdict := .premise },
  { id := "ch05.new-is-infinite", chapter := .ch 5, section_ := "Proprietary Technology",
    text := "The clearest way to be 10x better is to invent something new: value where there was none is, in theory, an infinite improvement.",
    kind := .argument,
    reading := "'Infinite' read as a limit: as the old value goes to zero, the ratio new/old exceeds any bound.",
    prop := ∀ v M : ℝ, 0 < v → ∃ δ > 0, ∀ b, 0 < b → b < δ → M < v / b,
    verdict := .proved fun v M hv => from_nothing_unbounded v M hv,
    note := "Needs the new thing to be valuable (v > 0); see ch05.palmpilot." },
  { id := "ch05.sleep-baldness", chapter := .ch 5, section_ := "Proprietary Technology",
    text := "A drug that safely removed the need for sleep, or a cure for baldness, would support a monopoly business.",
    kind := .empirical, reading := "Hypothetical examples; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch05.paypal-10x-ebay", chapter := .ch 5, section_ := "Proprietary Technology",
    text := "PayPal made buying and selling on eBay at least 10 times better: a mailed check took 7 to 10 days, while PayPal paid as soon as the auction ended.",
    kind := .numeric,
    reading := "Dimension: days until payment. Against the fastest check (7 days), PayPal is 10x faster if it pays within 0.7 days (16.8 hours).",
    prop := ∀ d : ℚ, 0 < d → d ≤ 7 / 10 → 10 ≤ 7 / d,
    verdict := .computed fun d hd h => by rw [le_div_iff₀ hd]; linarith },
  { id := "ch05.amazon-10x-books", chapter := .ch 5, section_ := "Proprietary Technology",
    text := "Amazon offered at least 10 times as many books as any other bookstore; a store might stock 100,000.",
    kind := .numeric,
    reading := "Ten times 100,000 titles implies at least a million, which fits the later 'millions of books to catalog'.",
    prop := (10 * 100000 : ℕ) = 1000000,
    verdict := .computed (by norm_num) },
  { id := "ch05.bn-lawsuit", chapter := .ch 5, section_ := "Proprietary Technology",
    text := "Amazon called itself Earth's largest bookstore; Barnes & Noble sued three days before Amazon's IPO, calling it a book broker.",
    kind := .empirical, reading := "Historical report; recorded as given.",
    prop := True, verdict := .premise },
  { id := "ch05.ipad-10x", chapter := .ch 5, section_ := "Proprietary Technology",
    text := "Earlier tablets (Windows XP Tablet PC Edition from 2002, Nokia's Internet Tablet from 2005) were a pain to use; the iPad improved on them by at least an order of magnitude, from unusable to useful.",
    kind := .argument,
    reading := "Design is hard to measure, so the 10x is inferred from 'unusable to useful': if the old usefulness is near zero, any useful product beats it by more than any ratio.",
    prop := ∀ v M : ℝ, 0 < v → ∃ δ > 0, ∀ b, 0 < b → b < δ → M < v / b,
    verdict := .proved fun v M hv => from_nothing_unbounded v M hv,
    note := "Valid, but the 10x here comes from calling the earlier products nearly useless, not from a measurement; this is the case that makes the 10x rule hard to test." },
  -- Network Effects
  { id := "ch05.network-effects-def", chapter := .ch 5, section_ := "Network Effects",
    text := "Network effects make a product more useful as more people use it; if all your friends are on Facebook, you should join too.",
    kind := .definition,
    reading := "A network effect: value to a user v(n) is strictly increasing in the number n of others on the network. The definition is satisfiable (v(n) = n), and under it a network with k > 0 of your friends is worth more to you than one with none; that step is the definition itself, so the check is only that the definition is not empty.",
    prop := ∃ v : ℕ → ℝ, StrictMono v ∧ ∀ k : ℕ, 0 < k → v 0 < v k,
    verdict := .witnessed ⟨fun n => (n : ℝ), fun _ _ h => by dsimp only; exact_mod_cast h,
      fun _ hk => by dsimp only; exact_mod_cast hk⟩ },
  { id := "ch05.network-needs-early-value", chapter := .ch 5, section_ := "Network Effects",
    text := "You never reap network effects unless the product is valuable to its very first users, when the network is small.",
    kind := .argument,
    reading := "Users join one at a time if the value at the current size beats the cost. If it does not at the starting size, the network stays at that size forever.",
    prop := ∀ (v : ℕ → ℝ) (cost : ℝ) (n₀ : ℕ), v n₀ ≤ cost → ∀ t, (joinStep v cost)^[t] n₀ = n₀,
    verdict := .proved fun v cost n₀ h t => stuck_if_no_early_value v cost n₀ h t },
  { id := "ch05.xanadu", chapter := .ch 5, section_ := "Network Effects",
    text := "Xanadu began in 1960 to link all computers in a two-way network, worked for over three decades, and folded as the web became common; it could only have worked at scale.",
    kind := .empirical, reading := "Historical example; it is the case v(small) = 0 of ch05.network-needs-early-value.",
    prop := True, verdict := .premise },
  { id := "ch05.network-start-small", chapter := .ch 5, section_ := "Network Effects",
    text := "So network businesses must start with especially small markets.",
    kind := .argument,
    reading := "As stated, from 'valuable when the network is small' to 'start in a small market'. If value depends on the absolute number of users, market size does not matter and the inference fails. It works if value depends on the share of one's own community that has joined, as with Facebook at Harvard.",
    prop := networkStartSmallAsStated,
    verdict := .repaired networkStartSmallIfLocal networkStartSmall_refuted networkStartSmall_repaired,
    flaw := some .nonSequitur, minor := true,
    note := "Minor. The step needs the premise that early value comes from density within a group, and the Facebook-at-Harvard example in the next sentence supplies it." },
  { id := "ch05.facebook-harvard", chapter := .ch 5, section_ := "Network Effects",
    text := "Facebook started with only Harvard students; the first product aimed to sign up all of Zuckerberg's classmates.",
    kind := .empirical, reading := "Historical example; recorded as given.",
    prop := True, verdict := .premise },
  { id := "ch05.mba-types", chapter := .ch 5, section_ := "Network Effects",
    text := "Successful network businesses are rarely started by MBA types, because the first markets look too small to be opportunities.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  -- Economies of Scale
  { id := "ch05.fixed-costs-spread", chapter := .ch 5, section_ := "Economies of Scale",
    text := "A monopoly gets stronger as it grows, because fixed costs are spread over more sales.",
    kind := .argument,
    reading := "Average cost F/q + m with fixed cost F > 0 falls strictly as quantity q grows.",
    prop := ∀ F m : ℝ, 0 < F → StrictAntiOn (avgCost F m) (Set.Ioi 0),
    verdict := .proved fun F m hF => avgCost_strictAnti F m hF },
  { id := "ch05.software-scale", chapter := .ch 5, section_ := "Economies of Scale",
    text := "Software startups can have especially dramatic economies of scale, because the marginal cost of another copy is close to zero.",
    kind := .argument,
    reading := "Growing from q1 to q2 cuts average cost by at most the factor q2/q1, and zero marginal cost reaches that maximum.",
    prop := (∀ F m q1 q2 : ℝ, 0 < F → 0 ≤ m → 0 < q1 → q1 ≤ q2 →
        avgCost F m q1 / avgCost F m q2 ≤ q2 / q1) ∧
      (∀ F q1 q2 : ℝ, 0 < F → 0 < q1 → 0 < q2 → avgCost F 0 q1 / avgCost F 0 q2 = q2 / q1),
    verdict := .proved ⟨scale_advantage, scale_advantage_zero_marginal⟩ },
  { id := "ch05.service-limited", chapter := .ch 5, section_ := "Economies of Scale",
    text := "Service businesses such as a yoga studio gain little from scale: more instructors and locations, but margins stay low.",
    kind := .argument,
    reading := "If each customer needs instructor time costing m, margin is at most (p − m)/p at every size.",
    prop := ∀ p F m q : ℝ, 0 < p → 0 ≤ F → 0 < q → (p - avgCost F m q) / p ≤ (p - m) / p,
    verdict := .proved service_margin_cap },
  { id := "ch05.scale-in-design", chapter := .ch 5, section_ := "Economies of Scale",
    text := "A good startup builds the potential for great scale into its first design; Twitter has over 250 million users and no inherent reason to stop growing.",
    kind := .normative,
    reading := "Advice plus an example; recorded as an assumption. 'No inherent reason to stop' read as 'no design limit short of everyone online'.",
    prop := True, verdict := .premise,
    note := "Taken literally, a finite population is an inherent limit; read as hyperbole." },
  -- Branding
  { id := "ch05.brand-monopoly-by-definition", chapter := .ch 5, section_ := "Branding",
    text := "A company has a monopoly on its own brand by definition, so a strong brand is a powerful way to claim a monopoly.",
    kind := .argument,
    reading := "The argument runs through 'strong': a rival is a close substitute unless the firm's brand reaches strength θ. Then, whenever there is any rival, the firm has a monopoly in the book's sense (no close substitute) exactly when its brand is that strong.",
    prop := strongBrandMonopoly,
    verdict := .proved strongBrandMonopoly_holds,
    note := "'Monopoly on its own brand' is wordplay, but the argument works through 'strong': sole ownership of a name that buyers see as having no close substitute. The Apple example then supplies that condition." },
  { id := "ch05.apple-brand", chapter := .ch 5, section_ := "Branding",
    text := "Apple is the strongest tech brand: design, materials, stores, advertising, premium pricing and Steve Jobs's charisma make its products seem a category of their own.",
    kind := .empirical, reading := "Recorded as given.",
    prop := True, verdict := .premise },
  { id := "ch05.surface-needs-substance", chapter := .ch 5, section_ := "Branding",
    text := "Copied surface techniques do not work without substance; starting with brand rather than substance is dangerous, and no technology company can be built on branding alone.",
    kind := .argument,
    reading := "A model in which both hold: brand as a multiplier on substance (our choice of form), so brand alone (substance 0) is worth nothing while, with real substance, a stronger brand adds value. This squares 'brand is a powerful way to monopoly' with 'not on branding alone'; it does not show that brand works this way.",
    prop := ∃ val : ℝ → ℝ → ℝ, (∀ b : ℝ, val b 0 = 0) ∧
      (∀ b b' s : ℝ, 0 < s → b < b' → val b s < val b' s),
    verdict := .witnessed ⟨brandValue, brand_needs_substance⟩ },
  { id := "ch05.apple-fundamentals", chapter := .ch 5, section_ := "Branding",
    text := "Apple's brand rests on proprietary hardware and software, scale large enough to set material prices, and network effects between developers and users.",
    kind := .empirical, reading := "Recorded as given.",
    prop := True, verdict := .premise },
  { id := "ch05.yahoo-mayer", chapter := .ch 5, section_ := "Branding",
    text := "Since mid-2012 Marissa Mayer has tried to make Yahoo! cool again ('people then products then traffic then revenue'), but the open question is what products it will make.",
    kind := .empirical, reading := "Historical example; recorded as given.",
    prop := True, verdict := .premise },
  { id := "ch05.jobs-focus", chapter := .ch 5, section_ := "Branding",
    text := "Returning to Apple, Jobs cut product lines to focus on a few chances for 10x improvements.",
    kind := .empirical, reading := "Historical example; recorded as given.",
    prop := True, verdict := .premise },
  -- Building a Monopoly
  { id := "ch05.choose-and-expand", chapter := .ch 5, section_ := "Building a Monopoly",
    text := "To make brand, scale, network effects and technology work, choose your market carefully and expand deliberately.",
    kind := .normative, reading := "Advice; recorded as an assumption.",
    prop := True, verdict := .premise },
  -- Start Small and Monopolize
  { id := "ch05.start-small-syllogism", chapter := .ch 5, section_ := "Start Small and Monopolize",
    text := "Every startup is small at the start; every monopoly dominates a large share of its market; therefore every startup should start with a very small market.",
    kind := .argument,
    reading := "As written: from 'small at the start' and 'monopolies hold a large share' to 'the starting market is small'. A firm that starts small in a big market and dominates it later satisfies both premises. The heading supplies the missing premise: monopolize the first market.",
    prop := startSmallAsStated,
    verdict := .repaired startSmallIfMonopolizeFirst startSmall_refuted startSmall_repaired,
    flaw := some .nonSequitur,
    note := "The two premises are about different times. With 'dominate your market from the start' added, a firm of size s holding share θ is in a market of size at most s/θ." },
  { id := "ch05.small-easier", chapter := .ch 5, section_ := "Start Small and Monopolize",
    text := "It is easier to dominate a small market than a large one.",
    kind := .argument,
    reading := "For a firm of fixed size s, its share s/M falls as the market size M grows.",
    prop := ∀ s M M' : ℝ, 0 < s → 0 < M → M < M' → s / M' < s / M,
    verdict := .proved fun s M M' hs hM h => div_lt_div_of_pos_left hs hM h },
  { id := "ch05.err-small", chapter := .ch 5, section_ := "Start Small and Monopolize",
    text := "Always err on the side of starting too small; if you think your first market might be too big, it almost certainly is.",
    kind := .normative, reading := "Advice; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch05.palmpilot", chapter := .ch 5, section_ := "Start Small and Monopolize",
    text := "Small does not mean nonexistent: PayPal's first product beamed money between PalmPilots, no one else did it, but nobody needed it, so there were no customers.",
    kind := .argument,
    reading := "Reconciles the story with 'something new is an infinite improvement': that holds only if the new thing has value. With value 0, there is no improvement at all, however new.",
    prop := ∀ v : ℝ, v = 0 → ¬∃ δ > 0, ∀ b, 0 < b → b < δ → 1 < v / b,
    verdict := .proved nothing_from_nothing,
    note := "No conflict with the 10x passage, which says 'something valuable'; the PalmPilot product was new but not valuable to anyone." },
  { id := "ch05.ebay-powersellers", chapter := .ch 5, section_ := "Start Small and Monopolize",
    text := "In late 1999 eBay had a few thousand PowerSellers; after three months PayPal served 25% of them.",
    kind := .numeric,
    reading := "'A few thousand' read as 2,000 to 9,999; a quarter of that is 500 to under 2,500 sellers.",
    prop := ∀ N : ℚ, 2000 ≤ N → N ≤ 9999 → 500 ≤ N / 4 ∧ N / 4 < 2500,
    verdict := .computed fun N h1 h2 => ⟨by linarith, by linarith⟩ },
  { id := "ch05.perfect-target", chapter := .ch 5, section_ := "Start Small and Monopolize",
    text := "The perfect target market is a small group of particular people, concentrated together and served by few or no competitors.",
    kind := .definition,
    reading := "The definition with thresholds of our choosing (at most 10,000 people, concentrated, at most one rival), applied to the book's two examples: a few thousand PowerSellers fit; millions of scattered PalmPilot owners do not. The thresholds decide the outcome, so this shows only that the definition can be applied and separates the examples.",
    prop := TargetMarket.perfect ⟨3000, true, 0⟩ = true ∧ TargetMarket.perfect ⟨3000000, false, 0⟩ = false,
    verdict := .witnessed (by decide) },
  { id := "ch05.big-market-bad", chapter := .ch 5, section_ := "Start Small and Monopolize",
    text := "Any big market is a bad choice, and a big market already served by competitors is worse.",
    kind := .normative, reading := "Advice; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch05.one-percent", chapter := .ch 5, section_ := "Start Small and Monopolize",
    text := "It is a red flag when founders talk about getting 1% of a $100 billion market.",
    kind := .normative,
    reading := "A warning sign for investors; recorded as an assumption. The arithmetic (1% of $100 billion is $1 billion) carries none of the claim.",
    prop := True, verdict := .premise },
  { id := "ch05.competition-zero-profit", chapter := .ch 5, section_ := "Start Small and Monopolize",
    text := "Even a foothold in a big market only keeps the lights on: cutthroat competition drives profits to zero.",
    kind := .argument,
    reading := "Cutthroat competition read as sellers of the same good who split the market at a common price p, where one that undercuts takes all of it. At any common price above cost c a small undercut pays more than the half share, so prices cannot rest above cost, and at cost profit is zero. Whether a foothold in a big market is like this is assumed.",
    prop := ∀ c p Q : ℝ, 0 < Q → c < p → ∃ p', c < p' ∧ p' < p ∧ (p - c) * Q / 2 < (p' - c) * Q,
    verdict := .proved fun c p Q hQ hcp => undercut_pays c p Q hQ hcp },
  -- Scaling Up
  { id := "ch05.concentric-expansion", chapter := .ch 5, section_ := "Scaling Up",
    text := "After dominating a niche, expand gradually into related, slightly broader markets.",
    kind := .argument,
    reading := "Moving from a market of size Mo, where you hold share s, to a broader one of size Mn, your share before you win anything new is s × Mo/Mn. A small step (the old market at least a fraction 1 − δ of the new) keeps it at least s(1 − δ); a big jump (the old market at most a fraction ε of the new) cuts it to at most s·ε.",
    prop := ∀ s Mo Mn δ ε : ℝ, 0 ≤ s → 0 < Mn →
      ((1 - δ) * Mn ≤ Mo → s * (1 - δ) ≤ s * Mo / Mn) ∧ (Mo ≤ ε * Mn → s * Mo / Mn ≤ s * ε),
    verdict := .proved fun s Mo Mn δ ε hs hMn => step_share s Mo Mn δ ε hs hMn },
  { id := "ch05.amazon-books", chapter := .ch 5, section_ := "Scaling Up",
    text := "Amazon started with books: millions to catalog, all about the same shape, easy to ship, and the rarest drew the keenest buyers.",
    kind := .empirical, reading := "Historical example; recorded as given.",
    prop := True, verdict := .premise },
  { id := "ch05.amazon-two-options", chapter := .ch 5, section_ := "Scaling Up",
    text := "Amazon then had two options: expand the number of people who read books, or expand into adjacent markets.",
    kind := .framework,
    reading := "As stated: revenue (share of book market plus other categories) can grow only if the book market grows or categories are added. A third route, a larger share of the existing book market, is left out; it is closed only if Amazon already held the whole market.",
    prop := twoOptionsAsStated,
    verdict := .repaired twoOptionsIfSaturated twoOptions_refuted twoOptions_repaired,
    flaw := some .falseDilemma, minor := true,
    note := "Minor. Read literally, the two options leave out winning mainstream buyers from other stores, which the book's own description leaves open; if the first option means growing Amazon's own book customers, the split is complete." },
  { id := "ch05.amazon-name", chapter := .ch 5, section_ := "Scaling Up",
    text := "The name Amazon captured the plan: first every book, then every kind of thing.",
    kind := .empirical, reading := "Interpretation; recorded as given.",
    prop := True, verdict := .premise },
  { id := "ch05.ebay-hobbyists", chapter := .ch 5, section_ := "Scaling Up",
    text := "eBay started by dominating small niches such as Beanie Babies and kept serving hobbyists before broadening.",
    kind := .empirical, reading := "Historical example; recorded as given.",
    prop := True, verdict := .premise },
  { id := "ch05.marketplace-natural-monopoly", chapter := .ch 5, section_ := "Scaling Up",
    text := "Marketplaces tend to natural monopoly because buyers go where the sellers are and sellers go where the buyers are.",
    kind := .argument,
    reading := "Buyers on a platform must see at least as many sellers there as on the other, and sellers likewise. Then both platforms can keep buyers only if their seller counts are exactly equal: any imbalance tips everyone to one side.",
    prop := ∀ bA bB sA sB : ℕ, (0 < bA → sB ≤ sA) → (0 < bB → sA ≤ sB) → 0 < bA → 0 < bB → sA = sB,
    verdict := .proved fun bA bB sA sB h1 h2 hA hB => by
      have := h1 hA
      have := h2 hB
      omega },
  { id := "ch05.ebay-obstacles", chapter := .ch 5, section_ := "Scaling Up",
    text := "eBay found auctions work for distinctive items like coins and stamps but not for commodities, so it is a smaller monopoly than people expected in 2004.",
    kind := .empirical, reading := "Historical example; recorded as given.",
    prop := True, verdict := .premise },
  { id := "ch05.sequencing", chapter := .ch 5, section_ := "Scaling Up",
    text := "Sequencing markets is underrated; the best companies make 'dominate a niche, then scale to adjacent markets' part of their founding story.",
    kind := .normative, reading := "Advice; recorded as an assumption.",
    prop := True, verdict := .premise },
  -- Don't Disrupt
  { id := "ch05.disruption-def", chapter := .ch 5, section_ := "Don't Disrupt",
    text := "Originally, disruption meant a firm using new technology to enter at the low end, improve over time, and overtake incumbents' premium products.",
    kind := .definition,
    reading := "Entrant quality e₀ + a·t against incumbent i₀ + b·t. If the entrant improves faster (a > b), it overtakes at some time, wherever it starts.",
    prop := ∀ e₀ i₀ a b : ℝ, b < a → ∃ t : ℕ, i₀ + b * t < e₀ + a * t,
    verdict := .proved entrant_overtakes },
  { id := "ch05.pc-mainframe", chapter := .ch 5, section_ := "Don't Disrupt",
    text := "PCs disrupted mainframes; mobile devices may now be doing the same to PCs.",
    kind := .empirical, reading := "Historical example; recorded as given.",
    prop := True, verdict := .premise },
  { id := "ch05.disruption-buzzword", chapter := .ch 5, section_ := "Don't Disrupt",
    text := "Disruption has become a buzzword, and it makes startups see themselves through incumbents' eyes and fixate on obstacles.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch05.opposition-not-new", chapter := .ch 5, section_ := "Don't Disrupt",
    text := "If your company can be summed up by its opposition to existing firms, it cannot be completely new and probably will not become a monopoly.",
    kind := .argument,
    reading := "Recorded as an assumption. Read 'summed up by opposition to firm g' as: g is a close substitute for it, and 'completely new' as: no existing firm is a close substitute. Under that reading the conclusion is immediate, so Lean adds nothing.",
    prop := True, verdict := .premise,
    note := "It does not clash with '10x better than an existing solution' (PayPal over checks): improving on an existing product is not the same as being defined by fighting its maker." },
  { id := "ch05.napster", chapter := .ch 5, section_ := "Don't Disrupt",
    text := "Napster's teenage founders threatened the music industry in 1999, made the cover of Time the next year, and were in bankruptcy court a year and a half later.",
    kind := .numeric,
    reading := "If the cover came at some time c in 2000, bankruptcy came between mid-2001 and mid-2002.",
    prop := ∀ c : ℚ, 2000 ≤ c → c < 2001 → 2001 + 1 / 2 ≤ c + 3 / 2 ∧ c + 3 / 2 < 2002 + 1 / 2,
    verdict := .computed fun c h1 h2 => ⟨by linarith, by linarith⟩,
    note := "Outside the book: Napster's bankruptcy filing, commonly dated June 2002, falls in this window." },
  { id := "ch05.disruptors-pick-fights", chapter := .ch 5, section_ := "Don't Disrupt",
    text := "Disruption attracts attention: disruptive companies often pick fights they cannot win, as Napster's very name suggested.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch05.paypal-visa", chapter := .ch 5, section_ := "Don't Disrupt",
    text := "PayPal took some business from Visa but, by expanding payments overall, gave Visa far more than it took: net positive, unlike Napster's negative-sum fight.",
    kind := .empirical,
    reading := "Recorded as an assumption. Visa's net change is what it gained minus what it lost, so 'gave far more than it took' and 'net positive' say the same thing; the substance is the empirical claim that the gain was larger.",
    prop := True, verdict := .premise },
  { id := "ch05.dont-disrupt", chapter := .ch 5, section_ := "Don't Disrupt",
    text := "When planning to expand into adjacent markets, do not disrupt: avoid competition as much as possible.",
    kind := .normative, reading := "Advice; recorded as an assumption.",
    prop := True, verdict := .premise },
  -- The Last Will Be First
  { id := "ch05.last-mover", chapter := .ch 5, section_ := "The Last Will Be First",
    text := "Moving first is a tactic, not a goal; being first does no good if someone unseats you. Better to be the last mover, making the last great development and earning monopoly profits for years.",
    kind := .argument,
    reading := "A first mover unseated at year T keeps the first T years; the last mover takes the rest. Under the chapter's own tech premise (most value after year T, q^T > 1/2), the last mover's share eventually exceeds the first mover's.",
    prop := ∀ q : ℝ, 0 ≤ q → q < 1 → ∀ T : ℕ, 1 / 2 < q ^ T → ∃ M, head q T < tail q T M,
    verdict := .proved fun q h0 h1 T hT => tail_beats_head q h0 h1 T hT,
    note := "Relies on ch05.tech-far-future. A first mover unseated after a long profitable run keeps real value, so 'does you no good' is a figure of speech for tech-style cash flows." },
  { id := "ch05.niche-then-scale", chapter := .ch 5, section_ := "The Last Will Be First",
    text := "The way to be the last mover is to dominate a small niche and scale up toward an ambitious long-term vision.",
    kind := .normative, reading := "Advice; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch05.endgame", chapter := .ch 5, section_ := "The Last Will Be First",
    text := "In this respect business is like chess: as Capablanca said, study the endgame before everything else.",
    kind := .normative, reading := "Analogy and quotation; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch05.consistent", chapter := .ch 5, section_ := "The Last Will Be First",
    text := "The chapter's premises used by its arguments can all hold at once.",
    kind := .argument,
    reading := "One model: a low-growth stream (q = 10/11), a tech stream (q = 23/24), the PayPal factor (575/592), a Times value of $1.9 billion, a firm that monopolizes a market twice its size, a local network effect, fixed costs spread by scale, brand as a multiplier on substance, and a 10x payment speed-up.",
    prop := consistentModel,
    verdict := .witnessed consistent_holds }
]

end ZeroToLean.Ch05
