import Mathlib
import ZeroToLean.Core

/-!
# Chapter 4: The Ideology of Competition

Concepts: creative monopoly against competition; competition as ideology; the educational
tournament; competition as war (rent dissipation in a contest); Marx's model of conflict
(difference) against Shakespeare's (sameness, with imitation driving rivals together); the
Microsoft–Google feud and Apple overtaking both; imitation (card readers, pet stores); Oracle's
rivalries; the PayPal/X.com merger; "fight and win"; Hamlet's eggshell.

This file is self-contained: it repeats the few market definitions it shares with Chapter 3.
-/

namespace ZeroToLean.Ch04

noncomputable section

/-! ## One market, linear demand `price = a - b q`, unit cost `c` -/

def profit (a b c q : ℝ) : ℝ := q * (a - b * q) - c * q
def monoQ (a b c : ℝ) : ℝ := (a - c) / (2 * b)
def compQ (a b c : ℝ) : ℝ := (a - c) / b
def consumerSurplus (b q : ℝ) : ℝ := b * q ^ 2 / 2

theorem mono_profit_eq (a b c : ℝ) (hb : 0 < b) :
    profit a b c (monoQ a b c) = (a - c) ^ 2 / (4 * b) := by
  have hb' : b ≠ 0 := hb.ne'
  unfold profit monoQ; field_simp; ring

theorem cs_mono (a b c : ℝ) (hb : 0 < b) :
    consumerSurplus b (monoQ a b c) = (a - c) ^ 2 / b / 8 := by
  have hb' : b ≠ 0 := hb.ne'
  unfold consumerSurplus monoQ; field_simp; ring

theorem cs_comp (a b c : ℝ) (hb : 0 < b) :
    consumerSurplus b (compQ a b c) = (a - c) ^ 2 / b / 2 := by
  have hb' : b ≠ 0 := hb.ne'
  unfold consumerSurplus compQ; field_simp

/-- A creative monopoly on a new product: buyers gain against the product not existing (surplus
0), and the creator profits. -/
theorem creative_monopoly (a b c : ℝ) (hb : 0 < b) (hac : c < a) :
    0 < consumerSurplus b (monoQ a b c) ∧ 0 < profit a b c (monoQ a b c) := by
  have hk : 0 < (a - c) ^ 2 / b := div_pos (pow_pos (sub_pos.mpr hac) 2) hb
  rw [cs_mono a b c hb, mono_profit_eq a b c hb]
  exact ⟨by linarith, div_pos (pow_pos (sub_pos.mpr hac) 2) (by linarith)⟩

/-- For one existing product, buyers do better under competition. -/
theorem buyers_prefer_competition (a b c : ℝ) (hb : 0 < b) (hac : c < a) :
    consumerSurplus b (monoQ a b c) < consumerSurplus b (compQ a b c) := by
  have hk : 0 < (a - c) ^ 2 / b := div_pos (pow_pos (sub_pos.mpr hac) 2) hb
  rw [cs_mono a b c hb, cs_comp a b c hb]; linarith

/-! ## Competition: no profit, no differentiation (Bertrand) -/

/-- Two sellers of the same good set prices; buyers take the cheaper and split a tie. Fixed
demand `Q`, unit cost `c`. Profit of the first seller. -/
def bertrand (c Q p₁ p₂ : ℝ) : ℝ :=
  if p₁ < p₂ then (p₁ - c) * Q else if p₁ = p₂ then (p₁ - c) * Q / 2 else 0

/-- Both pricing at cost is an equilibrium, and it leaves no profit for anybody. -/
theorem bertrand_eq (c Q : ℝ) (hQ : 0 < Q) :
    bertrand c Q c c = 0 ∧ ∀ p, bertrand c Q p c ≤ bertrand c Q c c := by
  have h0 : bertrand c Q c c = 0 := by simp [bertrand]
  refine ⟨h0, fun p => ?_⟩
  rw [h0]
  unfold bertrand
  split_ifs with h1 h2
  · nlinarith
  · rw [h2]; simp
  · exact le_rfl

/-! ## The more we compete, the less we gain (Cournot with `n` firms) -/

def cournotQ (a b c : ℝ) (n : ℕ) : ℝ := (a - c) / (b * ((n : ℝ) + 1))

/-- Profit of one firm producing `q` while the other `n - 1` produce `cournotQ` each. -/
def cournotProfit (a b c : ℝ) (n : ℕ) (q : ℝ) : ℝ :=
  q * (a - b * (q + ((n : ℝ) - 1) * cournotQ a b c n)) - c * q

theorem cournot_best (a b c : ℝ) (hb : 0 < b) (n : ℕ) (q : ℝ) :
    cournotProfit a b c n q ≤ cournotProfit a b c n (cournotQ a b c n) := by
  have hb' : b ≠ 0 := hb.ne'
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have h : cournotProfit a b c n (cournotQ a b c n) - cournotProfit a b c n q
      = b * (q - cournotQ a b c n) ^ 2 := by
    unfold cournotProfit cournotQ; field_simp; ring
  nlinarith [mul_nonneg hb.le (sq_nonneg (q - cournotQ a b c n))]

theorem cournot_value (a b c : ℝ) (hb : 0 < b) (n : ℕ) :
    cournotProfit a b c n (cournotQ a b c n) = (a - c) ^ 2 / (b * ((n : ℝ) + 1) ^ 2) := by
  have hb' : b ≠ 0 := hb.ne'
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold cournotProfit cournotQ; field_simp; ring

theorem more_rivals_less_profit (a b c : ℝ) (hb : 0 < b) (n m : ℕ) (hnm : n ≤ m) :
    cournotProfit a b c m (cournotQ a b c m) ≤ cournotProfit a b c n (cournotQ a b c n) := by
  rw [cournot_value a b c hb, cournot_value a b c hb]
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have h1 : ((n : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left h1 hb.le

/-! ## Competition as war: a contest that burns the prize (Tullock) -/

/-- Two rivals spend `x` and `y` fighting over a prize `V`; each wins with chance in proportion
to its spending. Expected payoff of the first. -/
def tullock (V x y : ℝ) : ℝ := V * x / (x + y) - x

theorem tullock_value (V : ℝ) (hV : 0 < V) : tullock V (V / 4) (V / 4) = V / 4 := by
  unfold tullock
  rw [show V / 4 + V / 4 = V / 2 by ring, show V * (V / 4) = V / 2 * (V / 2) by ring,
    mul_div_assoc, div_self (by positivity : V / 2 ≠ 0)]
  ring

/-- Spending `V / 4` each is an equilibrium: no other spending does better against it. -/
theorem tullock_nash (V x : ℝ) (hV : 0 < V) (hx : 0 ≤ x) :
    tullock V x (V / 4) ≤ tullock V (V / 4) (V / 4) := by
  rw [tullock_value V hV]
  unfold tullock
  have h1 : 0 < x + V / 4 := by linarith
  have key : V * x / (x + V / 4) ≤ x + V / 4 := by
    rw [div_le_iff₀ h1]; nlinarith [sq_nonneg (x - V / 4)]
  linarith

/-- A 50-50 merger gives each side half the prize; the fight leaves each a quarter. -/
theorem merger_beats_war (V : ℝ) (hV : 0 < V) : tullock V (V / 4) (V / 4) < V / 2 := by
  rw [tullock_value V hV]; linarith

/-- With chance `ρ` a crash ends the fight before anyone wins, and each fighter loses what it
spent. A merged firm that stopped fighting keeps half the prize if there is no crash, and rides
out a crash with some value `s ≥ 0`. The merger's edge is the fight's waste plus `ρ s`. -/
theorem crash_favours_merger (V ρ s : ℝ) (hV : 0 < V) (hs : 0 ≤ s) (hρ0 : 0 ≤ ρ) :
    ((1 - ρ) * (V / 2) + ρ * s) - ((1 - ρ) * tullock V (V / 4) (V / 4) + ρ * (-(V / 4)))
        = V / 4 + ρ * s ∧
      (1 - ρ) * tullock V (V / 4) (V / 4) + ρ * (-(V / 4)) < (1 - ρ) * (V / 2) + ρ * s := by
  rw [tullock_value V hV]
  refine ⟨by ring, ?_⟩
  nlinarith [mul_nonneg hρ0 hs]

/-- When the prize is worth less than the cost of fighting, the winner beats the loser but both
lose. -/
theorem not_worth_fighting (V x : ℝ) (hV : 0 < V) (h : V < x) :
    V - x < 0 ∧ -x < 0 ∧ -x < V - x := ⟨by linarith, by linarith, by linarith⟩

/-- As stated: every intermediate effort is beaten by not fighting or by going all out (spending
the whole prize). -/
def noMiddleGround : Prop :=
  ∀ V y x : ℝ, 0 < V → 0 < y → 0 < x → x < V →
    tullock V x y ≤ tullock V 0 y ∨ tullock V x y ≤ tullock V V y

theorem noMiddleGround_refuted : ¬noMiddleGround := by
  intro h
  rcases h 4 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) with h' | h' <;>
    norm_num [tullock] at h'

/-- A decisive contest: you win the prize `V` only if your effort reaches the threshold `T`. -/
def threshold (V T x : ℝ) : ℝ := (if T ≤ x then V else 0) - x

/-- Repaired: in a decisive contest, effort short of the threshold is beaten by no effort, and
effort past it by exactly the threshold. -/
def thresholdCorners : Prop :=
  ∀ V T x : ℝ, 0 < x → (x < T → threshold V T x < threshold V T 0) ∧
    (T < x → 0 ≤ T → threshold V T x < threshold V T T)

theorem threshold_corners : thresholdCorners := by
  intro V T x hx
  refine ⟨fun h => ?_, fun h hT => ?_⟩
  · have hT : ¬T ≤ x := not_le.mpr h
    have hT0 : ¬T ≤ 0 := not_le.mpr (by linarith)
    simp [threshold, hT, hT0]; linarith
  · simp [threshold, h.le]; linarith

/-! ## Marx and Shakespeare: rivals who imitate each other -/

/-- Each rival moves a fraction `α` of the way toward the other every round. -/
def imitate (α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + α * (p.2 - p.1), p.2 + α * (p.1 - p.2))

/-- How far apart the two rivals are. -/
def gap (p : ℝ × ℝ) : ℝ := p.2 - p.1

theorem gap_step (α : ℝ) (p : ℝ × ℝ) : gap (imitate α p) = (1 - 2 * α) * gap p := by
  simp only [gap, imitate]; ring

theorem gap_iter (α : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    gap ((imitate α)^[n] p) = (1 - 2 * α) ^ n * gap p := by
  induction n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', gap_step, ih]; ring

/-- Imitating rivals grow more alike every round. -/
theorem rivals_converge (α : ℝ) (hα0 : 0 < α) (hα : α < 1 / 2) (p : ℝ × ℝ) (hp : 0 < gap p)
    (n : ℕ) :
    0 < gap ((imitate α)^[n + 1] p) ∧ gap ((imitate α)^[n + 1] p) < gap ((imitate α)^[n] p) := by
  rw [gap_iter, gap_iter]
  have h1 : 0 < 1 - 2 * α := by linarith
  have hpow : 0 < (1 - 2 * α) ^ n := pow_pos h1 n
  constructor
  · exact mul_pos (pow_pos h1 _) hp
  · rw [pow_succ]; nlinarith [mul_pos hpow hp]

/-- Shakespeare: conflict falls with the gap. Then the feud escalates as the rivals converge. -/
theorem feud_escalates (α : ℝ) (hα0 : 0 < α) (hα : α < 1 / 2) (p : ℝ × ℝ) (hp : 0 < gap p)
    (h : ℝ → ℝ) (hh : StrictAnti h) (n : ℕ) :
    gap ((imitate α)^[n + 1] p) < gap ((imitate α)^[n] p) ∧
      h (gap ((imitate α)^[n] p)) < h (gap ((imitate α)^[n + 1] p)) := by
  have := (rivals_converge α hα0 hα p hp n).2
  exact ⟨this, hh this⟩

/-- Marx: conflict rises with the gap. Then converging rivals calm down. -/
theorem marx_predicts_calm (α : ℝ) (hα0 : 0 < α) (hα : α < 1 / 2) (p : ℝ × ℝ) (hp : 0 < gap p)
    (f : ℝ → ℝ) (hf : StrictMono f) (n : ℕ) :
    f (gap ((imitate α)^[n + 1] p)) < f (gap ((imitate α)^[n] p)) :=
  hf (rivals_converge α hα0 hα p hp n).2

theorem one_law_cannot_be_both (f : ℝ → ℝ) (hm : StrictMono f) (hs : StrictAnti f) : False := by
  have h1 := hm (show (0 : ℝ) < 1 by norm_num)
  have h2 := hs (show (0 : ℝ) < 1 by norm_num)
  linarith

theorem two_domains : ∃ fPolitics fBusiness : ℝ → ℝ, StrictMono fPolitics ∧ StrictAnti fBusiness :=
  ⟨id, fun x => -x, strictMono_id, fun _ _ h => neg_lt_neg h⟩

/-- Imitators never leave the ground the two started on: both stay between the starting
positions. -/
theorem stays_inside (α : ℝ) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (p : ℝ × ℝ) (hp : p.1 ≤ p.2) :
    p.1 ≤ (imitate α p).1 ∧ (imitate α p).1 ≤ (imitate α p).2 ∧ (imitate α p).2 ≤ p.2 := by
  simp only [imitate]
  have hd : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hp
  have h1 : 0 ≤ α * (p.2 - p.1) := mul_nonneg hα0 hd
  have h2 : 0 ≤ (1 - 2 * α) * (p.2 - p.1) := mul_nonneg (by linarith) hd
  refine ⟨by linarith, by nlinarith, by nlinarith⟩

theorem stays_inside_iter (α : ℝ) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (p : ℝ × ℝ) (hp : p.1 ≤ p.2)
    (n : ℕ) :
    p.1 ≤ ((imitate α)^[n] p).1 ∧ ((imitate α)^[n] p).1 ≤ ((imitate α)^[n] p).2 ∧
      ((imitate α)^[n] p).2 ≤ p.2 := by
  induction n with
  | zero => simpa using hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨k1, k2, k3⟩ := stays_inside α hα0 hα _ h2
    exact ⟨h1.trans k1, k2, k3.trans h3⟩

/-- Less sensitivity to others (a smaller `α`) keeps rivals further apart after any number of
rounds. -/
theorem less_imitation_more_distinct (α₁ α₂ : ℝ) (h12 : α₁ ≤ α₂) (h2 : α₂ ≤ 1 / 2)
    (p : ℝ × ℝ) (hp : 0 ≤ gap p) (n : ℕ) :
    gap ((imitate α₂)^[n] p) ≤ gap ((imitate α₁)^[n] p) := by
  rw [gap_iter, gap_iter]
  apply mul_le_mul_of_nonneg_right _ hp
  exact pow_le_pow_left₀ (by linarith) (by linarith) n

/-! ## Microsoft and Google -/

inductive Line
  | os
  | office
  | search
  | browser
  | tablet
  deriving DecidableEq

/-- Where each house started (operating systems and office software; a search engine) and the
fronts of the later war: Windows/Chrome OS, Office/Docs, Explorer/Chrome, Bing/Google Search,
Surface/Nexus. -/
def msEarly : Finset Line := {.os, .office}
def googleEarly : Finset Line := {.search}
def msLate : Finset Line := {.os, .office, .browser, .search, .tablet}
def googleLate : Finset Line := {.search, .os, .browser, .office, .tablet}

theorem fronts_fig : (msEarly ∩ googleEarly).card = 0 ∧ (msLate ∩ googleLate).card = 5 := by
  decide

/-- The feud as two observations: the product gap (lines not shared, out of 5) and the level of
conflict, before and after. -/
def msgGap : ℕ → ℝ := fun t => if t = 0 then 5 else 0
def msgConflict : ℕ → ℝ := fun t => if t = 0 then 0 else 5

theorem observations_refute_marx (gap' conflict : ℕ → ℝ) (t₀ t₁ : ℕ)
    (hg : gap' t₁ < gap' t₀) (hc : conflict t₀ < conflict t₁) :
    ¬∃ f : ℝ → ℝ, StrictMono f ∧ ∀ t, conflict t = f (gap' t) := by
  rintro ⟨f, hf, hfc⟩
  have := hf hg
  rw [← hfc, ← hfc] at this
  linarith

theorem shakespeare_fits :
    ∃ f : ℝ → ℝ, StrictAnti f ∧ ∀ t, msgConflict t = f (msgGap t) := by
  refine ⟨fun g => 5 - g, fun x y h => by show 5 - y < 5 - x; linarith, fun t => ?_⟩
  by_cases ht : t = 0 <;> simp [msgConflict, msgGap, ht]

def appleCap : ℚ := 500
def googleMsCap : ℚ := 467

theorem apple_fig : googleMsCap < appleCap ∧ appleCap / googleMsCap < 108 / 100 := by
  norm_num [appleCap, googleMsCap]

/-- Whether Microsoft and Google end up overtaken, given whether they fought each other and
whether Apple's phone business took off. -/
structure Story where
  overtaken : Bool → Bool → Prop

/-- As stated: they fought and were overtaken, so the war cost them the lead (without the war
they would not have been overtaken). -/
def warCausedIt : Prop :=
  ∀ (s : Story) (phone : Bool), s.overtaken true phone → ¬s.overtaken false phone

theorem warCausedIt_refuted : ¬warCausedIt := by
  intro h
  exact h ⟨fun _ phone => phone = true⟩ true rfl rfl

/-- Repaired: given the missing counterfactual (without the war they would have stayed ahead),
the war made the difference. -/
def warCausedItRepaired : Prop :=
  ∀ (s : Story) (phone : Bool), ¬s.overtaken false phone → s.overtaken true phone →
    s.overtaken true phone ∧ ¬s.overtaken false phone

theorem warCausedIt_repaired : warCausedItRepaired := fun _ _ h1 h2 => ⟨h2, h1⟩

/-- Two partial causes: the iPhone (Chapter 3's account) and the war (Chapter 4's). Each alone
leaves the pair ahead of Apple; together they fall behind. Only 500 and 467 are the book's. -/
theorem two_causes :
    ∃ base lossPhone lossWar apple : ℝ, 0 < lossPhone ∧ 0 < lossWar ∧
      apple ≤ base - lossPhone ∧ apple ≤ base - lossWar ∧ base - lossPhone - lossWar < apple :=
  ⟨600, 70, 63, 500, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Ellison's band: an enemy big enough to motivate, small enough not to threaten. -/
theorem enemy_band (lo hi : ℝ) (h : lo < hi) : ∃ s, lo < s ∧ s < hi :=
  ⟨(lo + hi) / 2, by linarith, by linarith⟩

/-- Rivalry can raise one side's payoff while lowering the pair's total. -/
theorem destructive_for_pair : ∃ oracle informix : ℝ, 0 < oracle ∧ oracle + informix < 0 :=
  ⟨1, -5, by norm_num, by norm_num⟩

/-! ## Fight, avoid, or merge -/

inductive Plan
  | avoid
  | allOut
  | merge
  | halfFight
  deriving DecidableEq

/-- The chapter's advice as one policy: avoid fights you can avoid; strike hard when you must
fight and can win; merge when you must fight and cannot win. -/
def policy (avoidable canWin : Bool) : Plan :=
  if avoidable then .avoid else if canWin then .allOut else .merge

theorem policy_consistent :
    (∀ w, policy true w = .avoid) ∧ policy false true = .allOut ∧ policy false false = .merge ∧
      ∀ x y, policy x y ≠ .halfFight := by
  refine ⟨fun w => rfl, rfl, rfl, ?_⟩
  intro x y; cases x <;> cases y <;> decide

/-! ## Chapter 3 against Chapter 4 -/

def closeSub (x y δ : ℝ) : Prop := x - y < δ ∧ y - x < δ

/-- Not facing a close substitute in search (Ch. 3) and fighting a war that includes search
(Ch. 4) are different relations and can hold together. -/
theorem search_reconciled :
    ∃ (google bing δ : ℝ) (rivalry : Prop), 0 < δ ∧ ¬closeSub google bing δ ∧ rivalry :=
  ⟨0, 2, 1, True, by norm_num, by norm_num [closeSub], trivial⟩

/-- Two senses of competition in one market: identical goods sold on price (zero profit) and
two rivals choosing quantities (positive profit). -/
theorem two_senses (a b c Q : ℝ) (hb : 0 < b) (hac : c < a) :
    bertrand c Q c c = 0 ∧ 0 < cournotProfit a b c 2 (cournotQ a b c 2) := by
  refine ⟨by simp [bertrand], ?_⟩
  rw [cournot_value a b c hb]
  exact div_pos (pow_pos (sub_pos.mpr hac) 2) (by positivity)

inductive Payco
  | confinity
  | xcom
  | merged
  deriving DecidableEq

/-- Email-payment companies by month, counting from January 1999 (= 0). The merger closes in
March 2000 (= 14). -/
def emailPayCos (t : ℕ) : Finset Payco := if t < 14 then {.confinity, .xcom} else {.merged}

theorem paypal_timeline : (emailPayCos 11).card = 2 ∧ (emailPayCos 30).card = 1 := by decide

/-! ## Small arithmetic -/

/-- Supreme Court clerkships: at most 60 a year ("a few dozen") among at least 20,000 graduates
("tens of thousands"). -/
theorem clerkship_fig : ∀ k n : ℚ, k ≤ 60 → 20000 ≤ n → k / n ≤ 3 / 1000 := by
  intro k n hk hn
  rw [div_le_iff₀ (by linarith)]
  linarith

/-! ## One model for the whole chapter -/

structure World where
  a : ℝ
  b : ℝ
  c : ℝ
  Q : ℝ
  V : ℝ
  α : ℝ
  conflict : ℝ → ℝ
  ρ : ℝ
  lo : ℝ
  hi : ℝ
  s : Story

def World.premises (w : World) : Prop :=
  0 < w.b ∧ w.c < w.a ∧ 0 < w.Q ∧ 0 < w.V ∧ 0 < w.α ∧ w.α < 1 / 2 ∧
    StrictAnti w.conflict ∧ 0 ≤ w.ρ ∧ w.ρ ≤ 1 ∧ w.lo < w.hi ∧
    w.s.overtaken true true ∧ googleMsCap < appleCap ∧
    (msEarly ∩ googleEarly).card = 0 ∧ (msLate ∩ googleLate).card = 5 ∧
    (emailPayCos 11).card = 2 ∧ (emailPayCos 30).card = 1

def theWorld : World where
  a := 2
  b := 1
  c := 1
  Q := 1
  V := 4
  α := 1 / 4
  conflict := fun x => -x
  ρ := 1 / 2
  lo := 1
  hi := 2
  s := ⟨fun _ phone => phone = true⟩

theorem theWorld_ok : theWorld.premises := by
  unfold World.premises
  refine ⟨by norm_num [theWorld], by norm_num [theWorld], by norm_num [theWorld],
    by norm_num [theWorld], by norm_num [theWorld], by norm_num [theWorld], ?_,
    by norm_num [theWorld], by norm_num [theWorld], by norm_num [theWorld], rfl,
    apple_fig.1, fronts_fig.1, fronts_fig.2, paypal_timeline.1, paypal_timeline.2⟩
  intro x y h
  show -y < -x
  linarith

/-! ## The ledger -/

open ZeroToLean in
def ledger : List Claim := [
  -- The Ideology of Competition
  { id := "ch04.creative-monopoly", chapter := .ch 4, section_ := "The Ideology of Competition",
    text := "Creative monopoly means new products that benefit everybody and lasting profits for the creator.",
    kind := .definition,
    reading := "A new product under linear demand, sold by its creator as a monopoly. 'Benefit everybody' is measured against the product not existing (buyer surplus 0).",
    prop := ∀ a b c : ℝ, 0 < b → c < a →
      0 < consumerSurplus b (monoQ a b c) ∧ 0 < profit a b c (monoQ a b c),
    verdict := .proved fun a b c hb hac => creative_monopoly a b c hb hac,
    note := "Holds against the no-product baseline. Against competitive supply of the same product buyers would do better (next claims)." },
  { id := "ch04.competition-no-profit", chapter := .ch 4, section_ := "The Ideology of Competition",
    text := "Competition means no profits for anybody, no meaningful differentiation, and a struggle for survival.",
    kind := .definition,
    reading := "Undifferentiated competition: two sellers of an identical good on price. Both pricing at cost is an equilibrium with zero profit.",
    prop := ∀ c Q : ℝ, 0 < Q → bertrand c Q c c = 0 ∧ ∀ p, bertrand c Q p c ≤ bertrand c Q c c,
    verdict := .proved fun c Q hQ => bertrand_eq c Q hQ,
    note := "Two firms are enough for zero profit when the goods are identical and they compete on price." },
  { id := "ch04.why-healthy", chapter := .ch 4, section_ := "The Ideology of Competition",
    text := "Why do people believe competition is healthy? Because competition is an ideology that distorts our thinking.",
    kind := .argument,
    reading := "Check whether a non-ideological reason exists: for one existing product, compare buyers' surplus under monopoly and under competition.",
    prop := ∀ a b c : ℝ, 0 < b → c < a →
      consumerSurplus b (monoQ a b c) < consumerSurplus b (compQ a b c),
    verdict := .proved fun a b c hb hac => buyers_prefer_competition a b c hb hac,
    note := "Buyers get four times the surplus under competition. Chapter 3 grants this for a static world, so there is a plain economic reason to call competition healthy; the ideology answer is at most part of the story. The chapter's 'no profits for anybody' counts producers only." },
  { id := "ch04.competition-is-ideology", chapter := .ch 4, section_ := "The Ideology of Competition",
    text := "Competition is more than an economic concept; it is the ideology that pervades society. We preach it, internalize it, and trap ourselves in it, and we have been trained to ignore this.",
    kind := .empirical, reading := "A claim about society; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch04.more-compete-less-gain", chapter := .ch 4, section_ := "The Ideology of Competition",
    text := "The more we compete, the less we gain.",
    kind := .argument,
    reading := "n firms choosing quantities (Cournot), linear demand. Each firm's equilibrium output beats any other output, and equilibrium profit per firm falls as n rises.",
    prop := ∀ a b c : ℝ, 0 < b →
      (∀ (n : ℕ) (q : ℝ), cournotProfit a b c n q ≤ cournotProfit a b c n (cournotQ a b c n)) ∧
        ∀ n m : ℕ, n ≤ m →
          cournotProfit a b c m (cournotQ a b c m) ≤ cournotProfit a b c n (cournotQ a b c n),
    verdict := .proved fun a b c hb => ⟨cournot_best a b c hb, more_rivals_less_profit a b c hb⟩,
    note := "Profit per firm is (a − c)² / (b(n + 1)²): it falls with every rival and tends to zero, the perfect-competition limit." },
  { id := "ch04.grades", chapter := .ch 4, section_ := "The Ideology of Competition",
    text := "Grades measure each student's competitiveness precisely; the highest marks bring status and credentials.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch04.same-subjects", chapter := .ch 4, section_ := "The Ideology of Competition",
    text := "Every young person is taught the same subjects in mostly the same ways, whatever their talents; those who do not learn well sitting at a desk are made to feel inferior.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch04.tournament", chapter := .ch 4, section_ := "The Ideology of Competition",
    text := "Higher up the tournament, competition beats students' dreams out of them; they fight equally smart peers for conventional careers such as consulting and banking.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch04.tuition", chapter := .ch 4, section_ := "The Ideology of Competition",
    text := "Students or their families pay hundreds of thousands of dollars in tuition that keeps rising faster than inflation.",
    kind := .empirical, reading := "No figures to recompute; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch04.stanford-sophomore", chapter := .ch 4, section_ := "The Ideology of Competition",
    text := "A friend predicted in the 8th-grade yearbook that four years later Thiel would enter Stanford as a sophomore; he did.",
    kind := .empirical,
    reading := "Autobiography; recorded as an assumption. There is no figure to recompute.",
    prop := True, verdict := .premise,
    note := "Four years after 8th grade is college entry on schedule, so the prediction is of one year of advanced standing, not of starting college early." },
  { id := "ch04.law-school", chapter := .ch 4, section_ := "The Ideology of Competition",
    text := "After a conventionally successful undergraduate career Thiel went to Stanford Law School and competed even harder for the standard badges.",
    kind := .empirical, reading := "Autobiography; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch04.clerkship-odds", chapter := .ch 4, section_ := "The Ideology of Competition",
    text := "Out of tens of thousands of law graduates each year, only a few dozen get a Supreme Court clerkship.",
    kind := .numeric,
    reading := "'A few dozen' read as at most 60; 'tens of thousands' as at least 20,000.",
    prop := ∀ k n : ℚ, k ≤ 60 → 20000 ≤ n → k / n ≤ 3 / 1000,
    verdict := .computed clerkship_fig,
    note := "At most 0.3% under any reading of the two phrases." },
  { id := "ch04.clerkship-interviews", chapter := .ch 4, section_ := "The Ideology of Competition",
    text := "After a year clerking on a federal appeals court, Thiel interviewed with Justices Kennedy and Scalia but did not get the clerkship, and was devastated.",
    kind := .empirical, reading := "Autobiography; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch04.glad-no-clerkship", chapter := .ch 4, section_ := "The Ideology of Competition",
    text := "In 2004 a law-school friend asked whether he was glad he missed the clerkship; in hindsight winning would have made his life worse, since he would have spent his career on depositions and other people's deals.",
    kind := .empirical,
    reading := "A counterfactual about one life; recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "The judgement is made knowing how the other path turned out (PayPal), and the path not taken cannot be observed. It is a reasonable view, not something the text can show." },
  { id := "ch04.rhodes-scholars", chapter := .ch 4, section_ := "The Ideology of Competition",
    text := "All Rhodes Scholars had a great future in their past.",
    kind := .empirical,
    reading := "A hyperbolic aphorism placed after the clerkship story, read as 'winning an elite contest can be a peak'. It is not offered as an inference from the story; recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "A hyperbolic aphorism meaning 'winning an elite contest can be a peak', not an inference from the clerkship story. Recorded as an unargued claim." },
  -- War and Peace
  { id := "ch04.business-as-war", chapter := .ch 4, section_ := "War and Peace",
    text := "Managers compare business to war: MBA students carry Clausewitz and Sun Tzu, and business talk is full of war words (headhunters, captive markets, making a killing).",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch04.competition-like-war", chapter := .ch 4, section_ := "War and Peace",
    text := "It is competition, not business, that is like war: said to be necessary and valiant, but in the end destructive.",
    kind := .argument,
    reading := "A contest for a prize V where each side's chance of winning is proportional to its spending. In equilibrium each spends V/4 and expects V/4.",
    prop := ∀ V : ℝ, 0 < V →
      (∀ x, 0 ≤ x → tullock V x (V / 4) ≤ tullock V (V / 4) (V / 4)) ∧
        tullock V (V / 4) (V / 4) = V / 4,
    verdict := .proved fun V hV => ⟨fun x hx => tullock_nash V x hV hx, tullock_value V hV⟩,
    note := "Together the rivals burn half the prize. 'Destructive' is proved for contests of this kind, not for every form of rivalry." },
  { id := "ch04.marx-model", chapter := .ch 4, section_ := "War and Peace",
    text := "For Marx, people fight because they are different; the greater the differences, the greater the conflict.",
    kind := .definition,
    reading := "Conflict is a strictly increasing function of the gap between the parties. Applied to rivals who imitate each other: the gap shrinks every round, so Marx predicts they calm down.",
    prop := ∀ (α : ℝ), 0 < α → α < 1 / 2 → ∀ (p : ℝ × ℝ), 0 < gap p → ∀ f : ℝ → ℝ, StrictMono f →
      ∀ n : ℕ, f (gap ((imitate α)^[n + 1] p)) < f (gap ((imitate α)^[n] p)),
    verdict := .proved fun α h0 h1 p hp f hf n => marx_predicts_calm α h0 h1 p hp f hf n },
  { id := "ch04.shakespeare-model", chapter := .ch 4, section_ := "War and Peace",
    text := "For Shakespeare, combatants look alike and have nothing to fight about, yet they hate each other and grow more alike as the feud escalates.",
    kind := .definition,
    reading := "Rivals imitate: each moves a fraction α of the way toward the other each round. Conflict is a strictly decreasing function of the gap. The gap shrinks and conflict rises together.",
    prop := ∀ (α : ℝ), 0 < α → α < 1 / 2 → ∀ (p : ℝ × ℝ), 0 < gap p → ∀ h : ℝ → ℝ, StrictAnti h →
      ∀ n : ℕ, gap ((imitate α)^[n + 1] p) < gap ((imitate α)^[n] p) ∧
        h (gap ((imitate α)^[n] p)) < h (gap ((imitate α)^[n + 1] p)),
    verdict := .proved fun α h0 h1 p hp h hh n => feud_escalates α h0 h1 p hp h hh n },
  { id := "ch04.marx-vs-shakespeare", chapter := .ch 4, section_ := "War and Peace",
    text := "Marx and Shakespeare give two models for understanding almost every kind of conflict; in business, at least, Shakespeare is the better guide.",
    kind := .framework,
    reading := "As one law for one domain the two cannot both hold (no conflict law rises and falls with the gap). A model with one law per domain (Marx for politics, Shakespeare for business) shows the pair is coherent; it says nothing about which law fits which domain.",
    prop := (∀ f : ℝ → ℝ, StrictMono f → StrictAnti f → False) ∧
      ∃ fPolitics fBusiness : ℝ → ℝ, StrictMono fPolitics ∧ StrictAnti fBusiness,
    verdict := .witnessed ⟨one_law_cannot_be_both, two_domains⟩,
    note := "The book's 'in business, at least' is what keeps the two models consistent." },
  { id := "ch04.rivals-obsess", chapter := .ch 4, section_ := "War and Peace",
    text := "Inside firms people obsess over rivals for promotion, then firms obsess over competitors, and everyone loses sight of what matters.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch04.alike-yet-different", chapter := .ch 4, section_ := "War and Peace",
    text := "(Check.) Microsoft and Google are 'sure to clash on account of their sameness', yet 'came from very different places': operating systems and office software against a search engine.",
    kind := .argument,
    reading := "Sameness of stature (two great houses run by alpha nerds, Shakespeare's 'alike in dignity') against difference of products. A model where the two houses have equal stature and starting product lines that share nothing.",
    prop := ∃ stature : Fin 2 → ℝ, stature 0 = stature 1 ∧ msEarly ∩ googleEarly = ∅,
    verdict := .witnessed ⟨fun _ => 1, rfl, by decide⟩,
    note := "Reconciled: the two statements measure different things. It matters for the test below: the starting difference in products is what Marx's model would point to." },
  { id := "ch04.five-fronts", chapter := .ch 4, section_ := "War and Peace",
    text := "As they grew they fixed on each other: Windows vs. Chrome OS, Bing vs. Google Search, Explorer vs. Chrome, Office vs. Docs, Surface vs. Nexus.",
    kind := .empirical,
    reading := "Recorded as an assumption. It is encoded as five product lines (msLate, googleLate) for ch04.shakespeare-test: at the start the two houses share none, after the war all five.",
    prop := True, verdict := .premise },
  { id := "ch04.shakespeare-test", chapter := .ch 4, section_ := "War and Peace",
    text := "Testing the Shakespearean model on Microsoft and Google shows it is the better guide in business.",
    kind := .argument,
    reading := "Observations: the product gap shrank (5 lines apart → 0) while conflict rose. Any such pair of observations rules out a Marx law (conflict increasing in the gap); a Shakespeare law fits the data.",
    prop := (∀ (gap' conflict : ℕ → ℝ) (t₀ t₁ : ℕ), gap' t₁ < gap' t₀ → conflict t₀ < conflict t₁ →
        ¬∃ f : ℝ → ℝ, StrictMono f ∧ ∀ t, conflict t = f (gap' t)) ∧
      ∃ f : ℝ → ℝ, StrictAnti f ∧ ∀ t, msgConflict t = f (msgGap t),
    verdict := .proved ⟨fun g c t₀ t₁ hg hc => observations_refute_marx g c t₀ t₁ hg hc, shakespeare_fits⟩,
    note := "Valid as a test between the two laws, using the joint movement of the gap and the conflict. It cannot say which came first: the book's story has the conflict causing the convergence as much as the reverse." },
  { id := "ch04.apple-overtook", chapter := .ch 4, section_ := "War and Peace",
    text := "In January 2013 Apple was worth $500 billion, while Google and Microsoft together were worth $467 billion.",
    kind := .numeric, reading := "Market capitalizations in billions of dollars.",
    prop := googleMsCap < appleCap ∧ appleCap / googleMsCap < 108 / 100,
    verdict := .computed apple_fig,
    note := "Apple exceeded the two combined by about 7%." },
  { id := "ch04.each-ahead-in-2010", chapter := .ch 4, section_ := "War and Peace",
    text := "Three years earlier, Microsoft and Google were each worth more than Apple.",
    kind := .empirical, reading := "No figures printed; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch04.war-cost-dominance", chapter := .ch 4, section_ := "War and Peace",
    text := "As war cost the Montagues and Capulets their children, it cost Microsoft and Google their dominance: Apple overtook them both. War is costly business.",
    kind := .argument,
    reading := "A causal story with two inputs: whether the two fought, and whether Apple's phone business took off. As stated: they fought and were overtaken, so without the war they would not have been.",
    prop := warCausedIt,
    verdict := .repaired warCausedItRepaired warCausedIt_refuted warCausedIt_repaired,
    flaw := some .nonSequitur,
    note := "The passage concludes that the rivalry cost them the lead because they fought and were then overtaken, without showing they would otherwise have stayed ahead. Chapter 3 credits iOS and mobile computing instead (see ch04.two-causes)." },
  { id := "ch04.two-causes", chapter := .ch 4, section_ := "War and Peace",
    text := "(Check.) Chapter 3 credits iOS and mobile computing with ending Microsoft's dominance; Chapter 4 credits the war with Google.",
    kind := .argument,
    reading := "Both as partial causes of the 2013 ranking: a model where each alone leaves the pair ahead of Apple and together they fall behind. Only 500 and 467 are the book's figures; the base value 600 and the losses 70 and 63 are ours.",
    prop := ∃ base lossPhone lossWar apple : ℝ, 0 < lossPhone ∧ 0 < lossWar ∧
      apple ≤ base - lossPhone ∧ apple ≤ base - lossWar ∧ base - lossPhone - lossWar < apple,
    verdict := .witnessed two_causes,
    note := "Reconciled: the two accounts can both be partly true. But then neither chapter's figures show how much of the fall each cause produced." },
  { id := "ch04.square-imitators", chapter := .ch 4, section_ := "War and Peace",
    text := "Square's square card reader (October 2010) was copied by NetSecure (half-moon), Intuit (cylinder) and, in March 2012, PayPal (triangle).",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch04.rivalry-copies-old", chapter := .ch 4, section_ := "War and Peace",
    text := "Rivalry makes us overemphasize old opportunities and slavishly copy what worked before.",
    kind := .argument,
    reading := "Imitating rivals on a line of positions. Under imitation both stay between their starting positions forever: no one explores new ground.",
    prop := ∀ (α : ℝ), 0 ≤ α → α ≤ 1 / 2 → ∀ (p : ℝ × ℝ), p.1 ≤ p.2 → ∀ n : ℕ,
      p.1 ≤ ((imitate α)^[n] p).1 ∧ ((imitate α)^[n] p).1 ≤ ((imitate α)^[n] p).2 ∧
        ((imitate α)^[n] p).2 ≤ p.2,
    verdict := .proved fun α h0 h1 p hp n => stays_inside_iter α h0 h1 p hp n },
  { id := "ch04.asperger-advantage", chapter := .ch 4, section_ := "War and Peace",
    text := "People less sensitive to social cues are less likely to copy those around them, which may partly explain an advantage in Silicon Valley.",
    kind := .argument,
    reading := "Sensitivity to social cues as the imitation rate α. A smaller α leaves rivals further apart after any number of rounds.",
    prop := ∀ α₁ α₂ : ℝ, α₁ ≤ α₂ → α₂ ≤ 1 / 2 → ∀ (p : ℝ × ℝ), 0 ≤ gap p → ∀ n : ℕ,
      gap ((imitate α₂)^[n] p) ≤ gap ((imitate α₁)^[n] p),
    verdict := .proved fun a₁ a₂ h12 h2 p hp n => less_imitation_more_distinct a₁ a₂ h12 h2 p hp n,
    note := "The mechanism is valid in the model. Whether such people in fact have an advantage is an empirical claim the book hedges ('may partially explain')." },
  { id := "ch04.pet-store-war", chapter := .ch 4, section_ := "War and Peace",
    text := "In the late 1990s Pets.com, PetStore.com, Petopia.com and dozens of others fought over online pet supplies, each obsessed with its rivals because there were no real differences; when Pets.com folded, $300 million of investment vanished.",
    kind := .empirical, reading := "Recorded as an assumption; the $300 million involves no arithmetic.",
    prop := True, verdict := .premise },
  { id := "ch04.everybody-loses", chapter := .ch 4, section_ := "War and Peace",
    text := "Winning is better than losing, but everybody loses when the war is not worth fighting.",
    kind := .argument,
    reading := "Prize V, each side spends x > V ('not worth fighting'). The winner gets V − x, the loser −x. Once 'not worth fighting' is read this way, 'everybody loses' holds by definition, so the check is only that both halves can hold at once: a model with V = 1, x = 2.",
    prop := ∃ V x : ℝ, 0 < V ∧ V < x ∧ V - x < 0 ∧ -x < 0 ∧ -x < V - x,
    verdict := .witnessed ⟨1, 2, by norm_num, by norm_num, not_worth_fighting 1 2 (by norm_num) (by norm_num)⟩,
    note := "Both halves hold at once, so the sentence is consistent." },
  { id := "ch04.ellison-siebel", chapter := .ch 4, section_ := "War and Peace",
    text := "Larry Ellison and his former protégé Tom Siebel, near-identical hard-charging Chicagoans, spent the late 1990s trying to sabotage each other, down to truckloads of ice cream sandwiches.",
    kind := .empirical, reading := "Recorded as an assumption; an instance of the Shakespeare model.",
    prop := True, verdict := .premise },
  { id := "ch04.ellison-enemy-theory", chapter := .ch 4, section_ := "War and Peace",
    text := "Ellison's theory: it is always good to have an enemy big enough to look threatening and motivate staff, but not big enough to threaten the company.",
    kind := .normative,
    reading := "A band of enemy sizes, above 'motivating' and below 'threatening'. The check is only that the band is not empty whenever the lower bound is below the upper, so the advice is coherent; whether such enemies help is assumed.",
    prop := ∀ lo hi : ℝ, lo < hi → ∃ s, lo < s ∧ s < hi,
    verdict := .witnessed fun lo hi h => enemy_band lo hi h },
  { id := "ch04.informix-billboards", chapter := .ch 4, section_ := "War and Peace",
    text := "In 1996 Informix put up billboards mocking Oracle; Oracle answered with a snail ad; Informix's CEO then ran a broken samurai sword aimed at Ellison personally.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch04.white-distracted", chapter := .ch 4, section_ := "War and Peace",
    text := "Perhaps Phil White spent too much time on the rivalry: while he made billboards, Informix imploded in an accounting scandal and he went to federal prison for securities fraud.",
    kind := .empirical, reading := "A hedged causal suggestion ('perhaps'); recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "The book hedges, so no causal claim is checked. The failure it describes is fraud, a cause other than failing to escape competition (compare ch03.failed-companies-same)." },
  { id := "ch04.destructive-vs-oracle", chapter := .ch 4, section_ := "War and Peace",
    text := "(Check.) Oracle sought enemies on purpose, and the book records harm only to its rivals. Does this fit 'competition is destructive'?",
    kind := .argument,
    reading := "'Destructive' read as lowering the rivals' combined payoff. A model where rivalry raises one side's payoff while the total falls; the figures are ours.",
    prop := ∃ oracle informix : ℝ, 0 < oracle ∧ oracle + informix < 0,
    verdict := .witnessed destructive_for_pair,
    note := "Reconciled under that reading. On a per-firm reading Oracle would be a counterexample the book does not discuss." },
  { id := "ch04.merge-if-cant-beat", chapter := .ch 4, section_ := "War and Peace",
    text := "If you can't beat a rival, it may be better to merge; Confinity and X.com did so 50-50.",
    kind := .normative,
    reading := "In the contest model each side expects V/4 from fighting; a 50-50 merger gives each V/2.",
    prop := ∀ V : ℝ, 0 < V → tullock V (V / 4) (V / 4) < V / 2,
    verdict := .proved fun V hV => merger_beats_war V hV },
  { id := "ch04.paypal-xcom-war", chapter := .ch 4, section_ := "War and Peace",
    text := "Thiel and Levchin started Confinity in 1998; after PayPal launched in late 1999, Elon Musk's X.com, four blocks away, matched it feature for feature. Staff worked 100-hour weeks and one engineer drew up a bomb.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "A 100-hour week is over 14 hours a day, seven days a week; the book itself calls it counterproductive." },
  { id := "ch04.crash-merger", chapter := .ch 4, section_ := "War and Peace",
    text := "In February 2000 both founders feared the bubble more than each other, since a crash would ruin both before the fight ended; so they merged.",
    kind := .argument,
    reading := "With chance ρ a crash ends the fight before anyone wins and each fighter loses what it spent; otherwise each expects V/4. A merged firm that stops fighting keeps V/2 if there is no crash and some value s ≥ 0 if there is one ('rode out the crash').",
    prop := ∀ V ρ s : ℝ, 0 < V → 0 ≤ s → 0 ≤ ρ →
      ((1 - ρ) * (V / 2) + ρ * s) - ((1 - ρ) * tullock V (V / 4) (V / 4) + ρ * (-(V / 4)))
          = V / 4 + ρ * s ∧
        (1 - ρ) * tullock V (V / 4) (V / 4) + ρ * (-(V / 4)) < (1 - ρ) * (V / 2) + ρ * s,
    verdict := .proved fun V ρ s hV hs h0 => crash_favours_merger V ρ s hV hs h0,
    note := "The merger's edge is V/4, the waste of the fight, plus ρ·s, what the merged firm keeps in a crash. Fear of the crash adds to a case that holds without it." },
  { id := "ch04.merged-and-survived", chapter := .ch 4, section_ := "War and Peace",
    text := "They met in early March at a café about equidistant from both offices, agreed a 50-50 merger, and as one team rode out the dot-com crash.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch04.fight-and-win", chapter := .ch 4, section_ := "War and Peace",
    text := "Sometimes you have to fight; then fight and win. There is no middle ground: throw no punches, or strike hard and end it quickly.",
    kind := .normative,
    reading := "As stated in a standard contest (chance of winning proportional to spending): any effort strictly between none and all-out (spending the whole prize) is beaten by one of the two.",
    prop := noMiddleGround,
    verdict := .repaired thresholdCorners noMiddleGround_refuted threshold_corners,
    flaw := some .falseDilemma, minor := true,
    note := "Minor. In a proportional contest the best reply can be moderate, but where effort short of a decisive level wins nothing, as in the winner-take-all markets the chapter describes, the sensible choices are no effort or enough to win." },
  { id := "ch04.fight-avoid-merge", chapter := .ch 4, section_ := "War and Peace",
    text := "(Check.) 'Avoid competition', 'fight and win when you must', 'merge if you can't win' and 'no middle ground': are they consistent, given that PayPal fought hard and then merged?",
    kind := .framework,
    reading := "The advice as one policy on two questions (can the fight be avoided? can you win?), with a merger counting as ending the fight. A policy exists that follows all four pieces of advice at once.",
    prop := ∃ pol : Bool → Bool → Plan, (∀ w, pol true w = .avoid) ∧ pol false true = .allOut ∧
      pol false false = .merge ∧ ∀ x y, pol x y ≠ .halfFight,
    verdict := .witnessed ⟨policy, policy_consistent⟩,
    note := "Reconciled: consistent once 'end it quickly' includes ending it by merger. PayPal's own path fits only that reading: it did not 'fight and win'." },
  { id := "ch04.hamlet-eggshell", chapter := .ch 4, section_ := "War and Peace",
    text := "For Hamlet, greatness means fighting even for an eggshell when honor is at stake; that logic is human but disastrous in business.",
    kind := .argument,
    reading := "Recorded as an assumption. Read an eggshell as a prize V worth less than the cost x of fighting; then 'even the winner ends below zero' (V − x < 0) holds by definition, so Lean adds nothing to the business point.",
    prop := True, verdict := .premise,
    note := "Thiel's reading of the speech is one standard reading; the lines are famously ambiguous. The business point does not depend on it." },
  { id := "ch04.sanity", chapter := .ch 4, section_ := "War and Peace",
    text := "If you can see competition as a destructive force rather than a sign of value, you are already saner than most.",
    kind := .normative, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch04.search-war-vs-ch3", chapter := .ch 4, section_ := "War and Peace",
    text := "(Check.) Chapter 3 says Google has not competed in search since the early 2000s and need not worry about competitors; Chapter 4 lists Bing vs. Google Search among the fronts of a war in which each house obsessed over the other.",
    kind := .argument,
    reading := "Chapter 3's 'competing' as facing a close substitute; Chapter 4's war as rivalry, a choice. A model where Bing is no close substitute while the two still fight.",
    prop := ∃ (google bing δ : ℝ) (rivalry : Prop), 0 < δ ∧ ¬closeSub google bing δ ∧ rivalry,
    verdict := .witnessed search_reconciled,
    note := "Reconciled: Google did not have to fight but did; that is the chapter's point that the war was 'entirely avoidable'. The reconciliation needs the two senses of 'compete' kept apart, which the book does not do explicitly." },
  { id := "ch04.no-profit-vs-google", chapter := .ch 4, section_ := "War and Peace",
    text := "(Check.) 'Competition means no profits for anybody', yet Google kept 21% of revenue as profit (Chapter 3) in the years it was at war with Microsoft.",
    kind := .argument,
    reading := "Two senses of competition in the same market: identical goods sold on price (zero profit) and rivals choosing quantities (positive profit).",
    prop := ∀ a b c Q : ℝ, 0 < b → c < a →
      bertrand c Q c c = 0 ∧ 0 < cournotProfit a b c 2 (cournotQ a b c 2),
    verdict := .proved fun a b c Q hb hac => two_senses a b c Q hb hac,
    note := "Reconciled: the opening uses 'competition' in the undifferentiated sense of Chapter 3 ('no meaningful differentiation'); the war stories are rivalry between differentiated, profitable firms. The chapter moves between the two senses without marking it, but no argument in it turns on the switch." },
  { id := "ch04.paypal-only-vs-xcom", chapter := .ch 4, section_ := "War and Peace",
    text := "(Check.) Chapter 3 calls PayPal in 2001 the only email-based payments company in the world; Chapter 4 has X.com copying it feature for feature in 1999.",
    kind := .argument,
    reading := "Email-payment companies by month from January 1999 (= 0). A timeline in which only the merged firm exists from March 2000 (month 14) on, with two firms in December 1999 and one in 2001.",
    prop := ∃ cos : ℕ → Finset Payco, (∀ t, 14 ≤ t → cos t = {.merged}) ∧
      (cos 11).card = 2 ∧ (cos 30).card = 1,
    verdict := .witnessed ⟨emailPayCos, fun t ht => by simp [emailPayCos, not_lt.mpr ht],
      paypal_timeline⟩,
    note := "Reconciled by the merger: two companies in December 1999, one in 2001. The model counts only the firms the book names." },
  { id := "ch04.consistent", chapter := .ch 4, section_ := "War and Peace",
    text := "The premises the chapter's arguments use can all hold at once.",
    kind := .framework,
    reading := "One model: linear demand with a > c; a positive prize; an imitation rate between 0 and 1/2; conflict falling with the gap (Shakespeare in business); a crash risk in [0, 1]; Ellison's band; the war-and-phone story; and the book's figures for market values, product lines and the PayPal timeline.",
    prop := ∃ w : World, w.premises,
    verdict := .witnessed ⟨theWorld, theWorld_ok⟩ }
]

end

end ZeroToLean.Ch04
