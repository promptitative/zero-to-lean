import Mathlib
import ZeroToLean.Core

/-!
# Chapter 9: Foundations

Concepts: "Thiel's law" (a startup messed up at its foundation cannot be fixed); the
universe and the Constitution as foundings; co-founders as marriage; ownership, possession
and control; board size; full-time involvement ("on the bus or off"); low CEO pay and cash
against equity; allocating equity; extending the founding.
-/

namespace ZeroToLean.Ch09

/-! ## Thiel's law

A history records, at each step, whether the foundation is still flawed and whether the
company is in a crisis on the order of bankruptcy. -/

structure History where
  flawed : ℕ → Prop
  crisis : ℕ → Prop

/-- The chapter's account of early errors: very hard to correct, and nobody even tries
before a crisis. Read: a flaw can go away at step `t + 1` only after a crisis at `t`. -/
def hardToCorrect (h : History) : Prop := ∀ t, h.flawed t → ¬h.flawed (t + 1) → h.crisis t

/-- Thiel's law as worded: a flaw at the founding stays forever. -/
def cannotBeFixed (h : History) : Prop := h.flawed 0 → ∀ t, h.flawed t

/-- The law as a consequence of the chapter's account. -/
def lawFromChapter : Prop := ∀ h : History, hardToCorrect h → cannotBeFixed h

theorem lawFromChapter_refuted : ¬lawFromChapter := by
  intro hlaw
  have := hlaw ⟨fun t => t = 0, fun _ => True⟩ (fun _ _ _ => trivial) rfl 1
  simp at this

/-- The narrower law: without a near-death crisis, a founding flaw is never fixed. -/
def lawWithoutCrisis : Prop :=
  ∀ h : History, hardToCorrect h → (∀ t, ¬h.crisis t) → cannotBeFixed h

theorem lawWithoutCrisis_holds : lawWithoutCrisis := by
  intro h hh hno h0 t
  induction t with
  | zero => exact h0
  | succ n ih =>
    by_contra hn
    exact hno n (hh n ih hn)

theorem fix_after_crisis : ∃ h : History, hardToCorrect h ∧ h.flawed 0 ∧ ∃ t, ¬h.flawed t :=
  ⟨⟨fun t => t = 0, fun _ => True⟩, fun _ _ _ => trivial, rfl, 1, by simp⟩

/-- Every great company differs from every other, yet all meet one necessary condition. -/
theorem unique_but_shared :
    ∃ (C : Type) (great : C → Prop) (sig : C → ℕ) (foundationRight : C → Prop),
      (∀ a b, great a → great b → a ≠ b → sig a ≠ sig b) ∧ (∀ c, great c → foundationRight c) ∧
      ∃ a b, great a ∧ great b ∧ a ≠ b :=
  ⟨ℕ, fun _ => True, id, fun _ => True, fun _ _ _ _ h => h, fun _ _ => trivial, 0, 1, trivial,
    trivial, by norm_num⟩

/-! ## Foundings: the universe and the Constitution -/

theorem big_bang_factor : (10 : ℝ) ^ 6 * (10 ^ 12 * 10 ^ 12) = 10 ^ 30 := by norm_num

theorem convention_years : (2014 : ℤ) - 227 = 1787 := by norm_num

theorem amendments_after_bill_of_rights : (27 : ℕ) - 10 = 17 := by norm_num

/-- 2010 census populations. -/
def popCA2010 : ℕ := 37253956
def popAK2010 : ℕ := 710231

theorem california_alaska : 50 * popAK2010 < popCA2010 ∧ popCA2010 < 53 * popAK2010 := by
  norm_num [popCA2010, popAK2010]

/-! ## Founding matrimony -/

/-- "Doomed" (this pair) and "you might hit the jackpot" (the policy of partnering with
strangers): a share `q` of strangers match and succeed at rate `sGood`; this pair did not. -/
theorem doomed_and_jackpot :
    ∃ q sGood sBad : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ sBad = 0 ∧ 0 < q * sGood + (1 - q) * sBad :=
  ⟨1 / 2, 1 / 5, 0, by norm_num, by norm_num, rfl, by norm_num⟩

/-- A random draw of partner never beats a known match. -/
theorem screening_helps (q sc si : ℝ) (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h : si ≤ sc) :
    q * sc + (1 - q) * si ≤ sc := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr h)]

/-! ## Ownership, possession and control -/

/-- A team is aligned when all its members want the same thing. -/
def aligned {P : Type} (team : Set P) (goal : P → ℕ) : Prop :=
  ∀ a ∈ team, ∀ b ∈ team, goal a = goal b

theorem solo_aligned_team_not :
    (∀ (P : Type) (x : P) (goal : P → ℕ), aligned {x} goal) ∧
      ∃ goal : Bool → ℕ, ¬aligned Set.univ goal := by
  refine ⟨fun P x goal a ha b hb => ?_, Bool.toNat, fun h => ?_⟩
  · rw [Set.mem_singleton_iff] at ha hb
    rw [ha, hb]
  · have := h true (Set.mem_univ _) false (Set.mem_univ _)
    simp at this

/-- Madison's line as an inference: from "angels → no structure needed" and "not angels",
conclude "structure needed". -/
def madisonAsWorded : Prop :=
  ∀ angels needed : Prop, (angels → ¬needed) → ¬angels → needed

theorem madisonAsWorded_refuted : ¬madisonAsWorded :=
  fun h => h False False (fun h => h.elim) id

/-- With the premise read the usual way: only angels could do without structure. -/
def madisonWithConverse : Prop :=
  ∀ angels needed : Prop, (¬angels → needed) → ¬angels → needed

theorem madisonWithConverse_holds : madisonWithConverse := fun _ _ h ha => h ha

/-- Who holds each of the three: ownership (equity), possession (day-to-day running),
control (formal governance). -/
structure Holdings (P : Type) where
  owns : P → Prop
  possesses : P → Prop
  controls : P → Prop

inductive DMVParty
  | citizen
  | clerk
  | official
  deriving DecidableEq

def dmv : Holdings DMVParty := ⟨(· = .citizen), (· = .clerk), (· = .official)⟩

theorem three_come_apart :
    (∃ (P : Type) (H : Holdings P) (x y z : P),
      (H.owns x ∧ ¬H.possesses x ∧ ¬H.controls x) ∧
      (H.possesses y ∧ ¬H.owns y ∧ ¬H.controls y) ∧
      (H.controls z ∧ ¬H.owns z ∧ ¬H.possesses z)) ∧
    ∃ H : Holdings Unit, H.owns () ∧ H.possesses () ∧ H.controls () :=
  ⟨⟨DMVParty, dmv, .citizen, .clerk, .official, by simp [dmv]⟩,
    ⟨fun _ => True, fun _ => True, fun _ => True⟩, trivial, trivial, trivial⟩

inductive Party
  | founder
  | employee
  | investor
  deriving DecidableEq

def typicalStartup : Holdings Party where
  owns _ := True
  possesses p := p = .founder ∨ p = .employee
  controls p := p = .founder ∨ p = .investor

theorem typical_allocation :
    typicalStartup.owns .founder ∧ typicalStartup.owns .employee ∧ typicalStartup.owns .investor ∧
      typicalStartup.possesses .founder ∧ typicalStartup.possesses .employee ∧
      ¬typicalStartup.possesses .investor ∧
      typicalStartup.controls .founder ∧ typicalStartup.controls .investor ∧
      ¬typicalStartup.controls .employee := by
  simp [typicalStartup]

theorem pairs_grow :
    Nat.choose 1 2 = 0 ∧ Nat.choose 3 2 = 3 ∧ ∀ a b : ℕ, a ≤ b → Nat.choose a 2 ≤ Nat.choose b 2 :=
  ⟨by decide, by decide, fun _ _ h => Nat.choose_le_choose 2 h⟩

/-- The DMV: service depends only on the clerk's choice, whatever owners wish and
controllers order. -/
theorem dmv_theory_fails :
    ∀ outcome : Bool → Bool → Bool → Bool, (∀ w o c, outcome w o c = c) →
      ¬(∀ w o c, w = true → o = true → outcome w o c = true) := by
  intro outcome h hall
  have := hall true true false rfl rfl
  rw [h] at this
  exact Bool.false_ne_true this

/-- A CEO's payoff from an action: his stake times the change in firm value, plus the
private benefit of possession. -/
def ceoPayoff (stake dValue perk : ℝ) : ℝ := stake * dValue + perk

theorem small_stake_prefers_perks :
    (∀ s dV₁ p₁ dV₂ p₂ : ℝ, s * (dV₂ - dV₁) < p₁ - p₂ → ceoPayoff s dV₂ p₂ < ceoPayoff s dV₁ p₁) ∧
      ceoPayoff (1 / 1000) 1000 0 < ceoPayoff (1 / 1000) 0 2 := by
  refine ⟨fun s dV₁ p₁ dV₂ p₂ h => ?_, by norm_num [ceoPayoff]⟩
  unfold ceoPayoff
  nlinarith

theorem short_term_pay :
    ∀ k cutShort investShort : ℝ, 0 < k → investShort < cutShort → k * investShort < k * cutShort :=
  fun _ _ _ hk h => mul_lt_mul_of_pos_left h hk

def startupSeats : Party → ℕ
  | .founder => 1
  | .employee => 0
  | .investor => 2

def boardTotal (seats : Party → ℕ) : ℕ := seats .founder + seats .employee + seats .investor

/-- Control read as holding the board majority. -/
def majority (seats : Party → ℕ) (p : Party) : Prop := boardTotal seats < 2 * seats p

theorem founders_vs_board :
    typicalStartup.owns .founder ∧ typicalStartup.possesses .founder ∧
      typicalStartup.owns .investor ∧ ¬typicalStartup.possesses .investor ∧
      0 < startupSeats .founder ∧ ¬majority startupSeats .founder ∧
      majority startupSeats .investor := by
  simp [typicalStartup, startupSeats, majority, boardTotal]

theorem board_figures :
    Nat.choose 3 2 = 3 ∧ Nat.choose 5 2 = 10 ∧ Nat.choose 9 2 = 36 ∧ 3 ≤ 5 ∧ 5 < 9 ∧
      (1 : ℝ) / 9 < 1 / 5 ∧ (1 : ℝ) / 5 < 1 / 3 :=
  ⟨by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Oversight `eff n` falls as the board grows; management's free rein is `1 - eff n`. -/
theorem no_size_best_for_both (eff : ℕ → ℝ) (h : StrictAnti eff) :
    ¬∃ n, ∀ k, eff k ≤ eff n ∧ 1 - eff k ≤ 1 - eff n := by
  rintro ⟨n, hn⟩
  have h1 := (hn (n + 1)).2
  have h2 := h (show n < n + 1 by omega)
  linarith

/-- The best size among the allowed ones. -/
def idealSize (eff : ℕ → ℝ) (feasible : ℕ → Prop) (n : ℕ) : Prop :=
  feasible n ∧ ∀ k, feasible k → eff k ≤ eff n

/-- As worded: if smaller is always better, three is the ideal size (any size from one up
allowed). -/
def threeIdealIfSmallerBetter : Prop :=
  ∀ eff : ℕ → ℝ, StrictAnti eff → idealSize eff (fun k => 1 ≤ k) 3

theorem threeIdeal_refuted : ¬threeIdealIfSmallerBetter := by
  intro h
  have := (h (fun k => -(k : ℝ)) (fun a b hab => neg_lt_neg (Nat.cast_lt.mpr hab))).2 1 le_rfl
  norm_num at this

/-- With the left-out constraints: at least two seats (founders and investors both sit) and
an odd number (no tied votes). -/
def threeIdealWithConstraints : Prop :=
  ∀ eff : ℕ → ℝ, StrictAnti eff → idealSize eff (fun k => 2 ≤ k ∧ k % 2 = 1) 3

theorem threeIdeal_repaired : threeIdealWithConstraints := by
  intro eff h
  refine ⟨⟨by norm_num, by norm_num⟩, fun k hk => h.antitone ?_⟩
  obtain ⟨hk2, hodd⟩ := hk
  omega

/-! ## On the bus or off the bus -/

theorem bus_rule_with_vendors :
    ∃ (P : Type) (involved onBoard fullTime : P → Prop),
      (∀ p, onBoard p → fullTime p) ∧ ∃ p, involved p ∧ ¬onBoard p :=
  ⟨Bool, fun _ => True, (· = true), (· = true), fun _ h => h, false, trivial, Bool.false_ne_true⟩

/-- An action's payoff to someone with equity share `e`: what it pays now plus `e` times what
it adds to the company later. -/
def actPayoff (e now later : ℝ) : ℝ := now + e * later

/-- Claiming (`n₁` now, `l₁` later) against creating (`n₂ < n₁` now, `l₂ > l₁` later): with no
stake claiming always wins; with a stake large enough to cover the gap, creating wins. -/
theorem no_stake_claims_now (n₁ l₁ n₂ l₂ : ℝ) (hn : n₂ < n₁) (_hl : l₁ < l₂) :
    actPayoff 0 n₂ l₂ < actPayoff 0 n₁ l₁ ∧
      ∀ e : ℝ, n₁ - n₂ ≤ e * (l₂ - l₁) → actPayoff e n₁ l₁ ≤ actPayoff e n₂ l₂ := by
  refine ⟨by simp only [actPayoff, zero_mul, add_zero]; exact hn, fun e he => ?_⟩
  unfold actPayoff
  rw [mul_sub] at he
  linarith

theorem salary_clause_and_cash :
    ∃ (W : Type) (opt sal al : W → Prop),
      (∀ w, al w → opt w ∨ sal w) ∧ (∀ w, ¬opt w → ¬al w) ∧ ∃ w, sal w ∧ ¬opt w :=
  ⟨Bool, (· = true), fun _ => True, (· = true), fun _ h => Or.inl h, fun _ h => h, false,
    trivial, Bool.false_ne_true⟩

/-! ## Cash is not king -/

/-- The pattern: across companies, conviction `c` sets pay `g c`, and lower pay goes with a
better outcome. -/
def payPattern (g : ℝ → ℝ) (out : ℝ → ℝ → ℝ) : Prop :=
  ∀ c₁ c₂, g c₁ < g c₂ → out c₂ (g c₂) < out c₁ (g c₁)

/-- What the advice needs: cutting a given CEO's pay improves that company. -/
def payCutHelps (out : ℝ → ℝ → ℝ) : Prop := ∀ c w₁ w₂, w₁ < w₂ → out c w₂ < out c w₁

def capFromPattern : Prop := ∀ g out, payPattern g out → payCutHelps out

theorem capFromPattern_refuted : ¬capFromPattern := by
  intro h
  have := h (fun c => -c) (fun c _ => c)
    (fun c₁ c₂ (h12 : -c₁ < -c₂) => show c₂ < c₁ by linarith) 0 0 1 (by norm_num)
  simp at this

/-- With the book's incentive story as a premise: pay itself lowers the outcome. -/
def cutHelpsIfIncentive : Prop :=
  ∀ (base : ℝ → ℝ) (k : ℝ), 0 < k → payCutHelps (fun c w => base c - k * w)

theorem cutHelpsIfIncentive_holds : cutHelpsIfIncentive := by
  intro base k hk c w₁ w₂ hw
  show base c - k * w₂ < base c - k * w₁
  have := mul_lt_mul_of_pos_left hw hk
  linarith

/-- A CEO with salary `S` and stake `s` picks a safe plan (keeps his job, value `Vs`) or a
bold one (keeps his job with chance `q`, value `Vb`). -/
def prefersSafe (S s q Vs Vb : ℝ) : Prop := q * S + s * Vb < S + s * Vs

theorem status_quo_threshold :
    ∀ S s q Vs Vb : ℝ, prefersSafe S s q Vs Vb ↔ s * (Vb - Vs) < (1 - q) * S := by
  intro S s q Vs Vb
  unfold prefersSafe
  constructor <;> intro h <;> nlinarith

/-- A pay ceiling: no one earns more than the CEO. -/
def payCeiling {E : Type} (pay : E → ℝ) (ceo : E) : Prop := ∀ e, pay e ≤ pay ceo

theorem lowest_vs_highest :
    (∀ (E : Type) (pay : E → ℝ) (ceo : E) (M : ℝ), payCeiling pay ceo → pay ceo ≤ M →
        ∀ e, pay e ≤ M) ∧
      ∃ pay : Bool → ℝ, (∀ e, pay true ≤ pay e) ∧ ¬payCeiling pay true := by
  refine ⟨fun _ _ _ _ h hM e => (h e).trans hM, fun b => cond b 1 2, ?_, ?_⟩
  · intro e
    cases e <;> norm_num
  · intro h
    have := h false
    norm_num at this

inductive CompType
  | salary
  | bonus
  | equity
  deriving DecidableEq

def contingent : CompType → Bool
  | .salary => false
  | .bonus => true
  | .equity => true

def futureLinked : CompType → Bool
  | .salary => false
  | .bonus => false
  | .equity => true

/-- Rank by future link first, then by dependence on results. -/
def compRank (p : CompType) : ℕ := 2 * (futureLinked p).toNat + (contingent p).toNat

theorem comp_order : compRank .salary < compRank .bonus ∧ compRank .bonus < compRank .equity := by
  decide

theorem only_equity_future : ∀ p : CompType, futureLinked p = true → p = .equity := by
  intro p h
  cases p <;> simp_all [futureLinked]

/-! ## Vested interests -/

theorem every_split_unfair :
    ∀ (P : Type) (seemsUnfair : (P → ℝ) → Prop),
      (∀ s : P → ℝ, (∀ a b, s a = s b) → seemsUnfair s) →
      (∀ s : P → ℝ, ¬(∀ a b, s a = s b) → seemsUnfair s) → ∀ s, seemsUnfair s := by
  intro P seemsUnfair hEq hNe s
  by_cases h : ∀ a b, s a = s b
  · exact hEq s h
  · exact hNe s h

/-- Shares rise with a criterion: whoever scores higher gets more. -/
def monotoneIn {P : Type} (crit share : P → ℝ) : Prop := ∀ a b, crit b < crit a → share b < share a

theorem no_split_fair_on_both :
    ∀ (P : Type) (risk contrib share : P → ℝ) (a b : P), risk b < risk a → contrib a < contrib b →
      ¬(monotoneIn risk share ∧ monotoneIn contrib share) :=
  fun _ _ _ _ a b hr hc ⟨h1, h2⟩ => lt_asymm (h1 a b hr) (h2 b a hc)

theorem facebook_ratio : (200000000 : ℝ) / 2000000 = 100 := by norm_num

theorem secrecy_and_resentment : ∀ U D R : Prop, (R ↔ U ∧ D) → U → (R ↔ D) := by
  intro U D R h hU
  tauto

/-- Most of ten people prefer cash; the one who prefers equity is committed. -/
theorem equity_screens :
    ∃ (prefersEquity : Fin 10 → Bool) (committed : Fin 10 → Prop),
      (Finset.univ.filter (fun w => prefersEquity w = true)).card < 5 ∧
      (∀ w, prefersEquity w = true → committed w) ∧ ∃ w, prefersEquity w = true :=
  ⟨fun w => decide (w.val = 0), fun w => w.val = 0, by decide, fun _ h => of_decide_eq_true h,
    0, by decide⟩

/-- As read: whoever takes equity over cash `C` is more patient (`δ`, today's value of a
dollar at payout) than whoever takes the cash, whatever their expected payouts `V`. -/
def revealsPatience : Prop :=
  ∀ δ₁ V₁ δ₂ V₂ C : ℝ, 0 < V₁ → 0 < V₂ → C < δ₁ * V₁ → δ₂ * V₂ ≤ C → δ₂ < δ₁

theorem revealsPatience_refuted : ¬revealsPatience := by
  intro h
  have := h (1 / 10) 100 (1 / 2) 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- With the same expected payout for both people. -/
def revealsPatienceSameBeliefs : Prop :=
  ∀ δ₁ δ₂ V C : ℝ, 0 < V → C < δ₁ * V → δ₂ * V ≤ C → δ₂ < δ₁

theorem revealsPatienceSameBeliefs_holds : revealsPatienceSameBeliefs := by
  intro δ₁ δ₂ V C hV h1 h2
  by_contra hle
  have := mul_le_mul_of_nonneg_right (not_lt.mp hle) hV.le
  linarith

/-! ## Extending the founding -/

def foundingMoment (t : ℕ) : Prop := t = 0

def foundingPeriod (creating : ℕ → Prop) (t : ℕ) : Prop := ∀ s ≤ t, creating s

theorem two_foundings :
    (∀ t t', foundingMoment t → foundingMoment t' → t = t') ∧
      (∃ creating : ℕ → Prop, ∀ t, foundingPeriod creating t) ∧
      ∀ (creating : ℕ → Prop) (s : ℕ), ¬creating s → ∀ t, s ≤ t → ¬foundingPeriod creating t :=
  ⟨fun _ _ (h : _ = 0) (h' : _ = 0) => h.trans h'.symm, ⟨fun _ => True, fun _ _ _ => trivial⟩,
    fun _ s hs _ hst hp => hs (hp s hst)⟩

/-! ## Consistency -/

theorem ch09_consistent :
    ∃ (h : History) (eff : ℕ → ℝ) (q sc si : ℝ) (seemsUnfair : (Bool → ℝ) → Prop),
      hardToCorrect h ∧ h.flawed 0 ∧ (∀ t, ¬h.crisis t) ∧ (∀ t, h.flawed t) ∧
      StrictAnti eff ∧ idealSize eff (fun k => 2 ≤ k ∧ k % 2 = 1) 3 ∧
      ¬majority startupSeats .founder ∧ majority startupSeats .investor ∧
      0 ≤ q ∧ q ≤ 1 ∧ si ≤ sc ∧ 0 < q * sc + (1 - q) * si ∧
      (∀ s : Bool → ℝ, (∀ a b, s a = s b) → seemsUnfair s) ∧
      (∀ s : Bool → ℝ, ¬(∀ a b, s a = s b) → seemsUnfair s) := by
  have hanti : StrictAnti (fun k : ℕ => -(k : ℝ)) := fun a b hab => neg_lt_neg (Nat.cast_lt.mpr hab)
  refine ⟨⟨fun _ => True, fun _ => False⟩, fun k => -(k : ℝ), 1 / 2, 1 / 5, 0, fun _ => True,
    fun _ _ hn => absurd trivial hn, trivial, fun _ h => h, fun _ => trivial, hanti,
    threeIdeal_repaired _ hanti, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ _ => trivial, fun _ _ => trivial⟩
  · simp [majority, boardTotal, startupSeats]
  · simp [majority, boardTotal, startupSeats]

/-! ## The ledger -/

open ZeroToLean in
def ledger : List Claim := [
  -- Opening
  { id := "ch09.thiels-law", chapter := .ch 9, section_ := "Foundations",
    text := "Thiel's law: a startup messed up at its foundation cannot be fixed.",
    kind := .argument,
    reading := "A history marks, at each step, whether the foundation is still flawed and whether there is a crisis. The chapter's own support (early errors are very hard to correct; nobody tries before a crisis on the order of bankruptcy) is read as: a flaw can go away only right after a crisis. We test whether that support yields the law as worded: a flaw at step 0 stays forever.",
    prop := lawFromChapter,
    verdict := .repaired lawWithoutCrisis lawFromChapter_refuted lawWithoutCrisis_holds,
    flaw := some .nonSequitur, minor := true,
    note := "The slogan says 'cannot be fixed', but the chapter's own gloss is 'very hard to correct', perhaps needing a near-bankruptcy crisis. The evidence supports the narrower law proved here: without such a crisis, a founding flaw stays." },
  { id := "ch09.fixable-after-crisis", chapter := .ch 9, section_ := "Foundations",
    text := "Bad early decisions, such as the wrong partners or hires, are very hard to correct; it may take a crisis on the order of bankruptcy before anyone tries.",
    kind := .argument,
    reading := "'Very hard' read as possible but costly: a flaw can be fixed only after a crisis. A model shows this account is consistent with a fix actually happening.",
    prop := ∃ h : History, hardToCorrect h ∧ h.flawed 0 ∧ ∃ t, ¬h.flawed t,
    verdict := .witnessed fix_after_crisis,
    note := "Consistent, and it allows a fix after a crisis. This supports the narrow (cost) reading of Thiel's law, not the absolute one." },
  { id := "ch09.unique-but-shared", chapter := .ch 9, section_ := "Foundations",
    text := "Every great company is unique, but every business must get a few things right at the beginning.",
    kind := .argument,
    reading := "Unique: any two distinct great companies differ in some feature. Shared: all great companies meet one necessary condition, a sound foundation.",
    prop := ∃ (C : Type) (great : C → Prop) (sig : C → ℕ) (foundationRight : C → Prop),
      (∀ a b, great a → great b → a ≠ b → sig a ≠ sig b) ∧ (∀ c, great c → foundationRight c) ∧
      ∃ a b, great a ∧ great b ∧ a ≠ b,
    verdict := .witnessed unique_but_shared,
    note := "No conflict with the Preface's 'no formula': a shared necessary condition is not a recipe that guarantees success." },
  { id := "ch09.big-bang-figure", chapter := .ch 9, section_ := "Foundations",
    text := "In its earliest microseconds the universe expanded by a factor of 10^30, a million trillion trillion.",
    kind := .numeric,
    reading := "The '1030' in the text is 10^30 with the superscript lost. A million is 10^6 and a trillion is 10^12.",
    prop := (10 : ℝ) ^ 6 * (10 ^ 12 * 10 ^ 12) = 10 ^ 30,
    verdict := .computed big_bang_factor },
  { id := "ch09.early-universe", chapter := .ch 9, section_ := "Foundations",
    text := "The universe was founded 13.8 billion years ago, and in its first moments the laws of physics differed from today's.",
    kind := .empirical, reading := "Cosmology; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch09.convention-227-years", chapter := .ch 9, section_ := "Foundations",
    text := "The country was founded 227 years ago at the Constitutional Convention in Philadelphia.",
    kind := .numeric,
    reading := "'Now' is the book's 2014 publication year; the founding is the 1787 Convention named in the same passage, not 1776.",
    prop := (2014 : ℤ) - 227 = 1787,
    verdict := .computed convention_years },
  { id := "ch09.amendments-17", chapter := .ch 9, section_ := "Foundations",
    text := "After the Bill of Rights was ratified in 1791, the Constitution has been amended only 17 times.",
    kind := .numeric,
    reading := "Outside fact: 27 amendments by 2014, the first 10 being the Bill of Rights.",
    prop := (27 : ℕ) - 10 = 17,
    verdict := .computed amendments_after_bill_of_rights },
  { id := "ch09.california-alaska", chapter := .ch 9, section_ := "Foundations",
    text := "California has more than 50 times as many people as Alaska but the same representation in the Senate.",
    kind := .numeric,
    reading := "2010 census (outside data): California 37,253,956, Alaska 710,231. Equal seats make a person's Senate weight inversely proportional to the state's population.",
    prop := 50 * popAK2010 < popCA2010 ∧ popCA2010 < 53 * popAK2010,
    verdict := .computed california_alaska,
    note := "The ratio is about 52.5." },
  { id := "ch09.senate-stuck", chapter := .ch 9, section_ := "Foundations",
    text := "Equal Senate representation may be a feature, but we are probably stuck with it; another constitutional convention is unlikely.",
    kind := .empirical, reading := "A forecast; recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "Article V bars depriving a state of equal Senate votes without its consent, which supports 'stuck'. Not checked by Lean." },
  { id := "ch09.first-things-first", chapter := .ch 9, section_ := "Foundations",
    text := "A founder's first job is to get the first things right, because a great company cannot be built on a flawed foundation.",
    kind := .normative, reading := "Advice; recorded as an assumption.",
    prop := True, verdict := .premise },
  -- Founding matrimony
  { id := "ch09.cofounder-marriage", chapter := .ch 9, section_ := "Founding Matrimony",
    text := "Choosing whom to start with is the first and most crucial decision; it is like marriage, and founder conflict is as ugly as divorce.",
    kind := .normative, reading := "An analogy and advice; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch09.optimism-blinds", chapter := .ch 9, section_ := "Founding Matrimony",
    text := "Optimism at the start keeps people from thinking soberly about what could go wrong; if founders split, the company suffers.",
    kind := .empirical, reading := "A claim about behaviour; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch09.luke-story", chapter := .ch 9, section_ := "Founding Matrimony",
    text := "A year before PayPal, Thiel invested in Luke Nosek's first startup; Nosek and a co-founder met at a networking event, were a terrible match, and the company blew up.",
    kind := .empirical, reading := "Anecdote; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch09.doomed-vs-jackpot", chapter := .ch 9, section_ := "Founding Matrimony",
    text := "That company was doomed from the beginning; starting with a near stranger is like marrying someone met at a Vegas slot machine: you might hit the jackpot, but probably won't.",
    kind := .argument,
    reading := "'Doomed' is about this pair: its chance of success was 0. 'Might hit the jackpot' is about the policy of partnering with strangers: a share q of strangers match, so the policy's chance is above 0.",
    prop := ∃ q sGood sBad : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ sBad = 0 ∧ 0 < q * sGood + (1 - q) * sBad,
    verdict := .witnessed doomed_and_jackpot,
    note := "The two statements hold together. But a single failure cannot tell a doomed pair from an unlucky one, so 'doomed from the beginning' is a judgement made after the fact." },
  { id := "ch09.prehistory", chapter := .ch 9, section_ := "Founding Matrimony",
    text := "Founders should share a prehistory before starting a company together; otherwise they are just rolling dice.",
    kind := .argument,
    reading := "Without a shared history the partner is a random draw: a match with chance q (success rate sc) or a mismatch (rate si ≤ sc). A shared history lets founders pick a known match. The draw never beats the known match.",
    prop := ∀ q sc si : ℝ, 0 ≤ q → q ≤ 1 → si ≤ sc → q * sc + (1 - q) * si ≤ sc,
    verdict := .proved screening_helps },
  -- Ownership, possession, and control
  { id := "ch09.sole-proprietor", chapter := .ch 9, section_ := "Ownership, Possession, and Control",
    text := "Working for yourself guarantees alignment but limits what kind of company you can build.",
    kind := .argument,
    reading := "Aligned: all team members want the same thing. A team of one is always aligned; a team of two need not be.",
    prop := (∀ (P : Type) (x : P) (goal : P → ℕ), aligned {x} goal) ∧
      ∃ goal : Bool → ℕ, ¬aligned Set.univ goal,
    verdict := .proved solo_aligned_team_not,
    note := "The aside that every mind is divided against itself does not conflict: alignment here is between people, 'in business at least'." },
  { id := "ch09.team-needed", chapter := .ch 9, section_ := "Ownership, Possession, and Control",
    text := "It is very hard to go from 0 to 1 without a team.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch09.madison", chapter := .ch 9, section_ := "Ownership, Possession, and Control",
    text := "Anarchic companies miss Madison's point: if men were angels no government would be needed, but men are not angels; that is why companies need defined roles and structure.",
    kind := .argument,
    reading := "Read as intended: only angels could do without structure (not angels → structure needed); men are not angels; so structure is needed. Read literally ('angels → no structure needed') the step would deny the antecedent (theorem madisonAsWorded_refuted), but that is not what Madison or the book means.",
    prop := madisonWithConverse,
    verdict := .proved madisonWithConverse_holds,
    note := "Read as intended, the step is valid. Its premise is asserted, with the DMV and GM cases as support." },
  { id := "ch09.three-concepts", chapter := .ch 9, section_ := "Ownership, Possession, and Control",
    text := "Distinguish ownership (who legally owns the equity), possession (who runs the company day to day) and control (who formally governs).",
    kind := .framework,
    reading := "Each is a predicate on parties. They are separable if a party can hold any one without the other two; a sole proprietor holds all three.",
    prop := (∃ (P : Type) (H : Holdings P) (x y z : P),
      (H.owns x ∧ ¬H.possesses x ∧ ¬H.controls x) ∧
      (H.possesses y ∧ ¬H.owns y ∧ ¬H.controls y) ∧
      (H.controls z ∧ ¬H.owns z ∧ ¬H.possesses z)) ∧
      ∃ H : Holdings Unit, H.owns () ∧ H.possesses () ∧ H.controls (),
    verdict := .witnessed three_come_apart,
    note := "Fully separable, as the book needs: the DMV splits them cleanly (citizens own, clerks possess, officials control)." },
  { id := "ch09.typical-allocation", chapter := .ch 9, section_ := "Ownership, Possession, and Control",
    text := "A typical startup gives ownership to founders, employees and investors, possession to managers and employees, and control to a board of founders and investors.",
    kind := .framework,
    reading := "Encoded as three predicates on founder, employee, investor; founders count among the managers. The model shows the allocation is coherent, not that startups follow it.",
    prop := typicalStartup.owns .founder ∧ typicalStartup.owns .employee ∧ typicalStartup.owns .investor ∧
      typicalStartup.possesses .founder ∧ typicalStartup.possesses .employee ∧
      ¬typicalStartup.possesses .investor ∧
      typicalStartup.controls .founder ∧ typicalStartup.controls .investor ∧
      ¬typicalStartup.controls .employee,
    verdict := .witnessed typical_allocation },
  { id := "ch09.division-multiplies", chapter := .ch 9, section_ := "Ownership, Possession, and Control",
    text := "Giving the three functions to different people makes sense but multiplies the chances for misalignment.",
    kind := .argument,
    reading := "Count pairs of distinct holders who could disagree: k holders give k choose 2 pairs. One holder gives 0, three give 3, and the count never falls as holders are added.",
    prop := Nat.choose 1 2 = 0 ∧ Nat.choose 3 2 = 3 ∧ ∀ a b : ℕ, a ≤ b → Nat.choose a 2 ≤ Nat.choose b 2,
    verdict := .proved pairs_grow },
  { id := "ch09.dmv", chapter := .ch 9, section_ := "Ownership, Possession, and Control",
    text := "In theory citizens own the DMV and their representatives control it, so you should get what you need; in practice clerks hold possession, answer to nobody, and decide your service.",
    kind := .argument,
    reading := "Service is a function of the owner's wish, the controller's order and the clerk's choice. 'Accountable to nobody' read as: service equals the clerk's choice. The theory's promise: wish and order give service.",
    prop := ∀ outcome : Bool → Bool → Bool → Bool, (∀ w o c, outcome w o c = c) →
      ¬(∀ w o c, w = true → o = true → outcome w o c = true),
    verdict := .proved dmv_theory_fails,
    note := "Valid: when possession is unaccountable, ownership and control are nominal." },
  { id := "ch09.gm-ceo", chapter := .ch 9, section_ := "Ownership, Possession, and Control",
    text := "A big-company CEO owns a trivial share of the stock, so he is led to reward himself through possession rather than ownership.",
    kind := .argument,
    reading := "Payoff = stake × change in firm value + private perk. With a 0.1% stake, a perk worth 2 beats adding 1,000 to firm value.",
    prop := (∀ s dV₁ p₁ dV₂ p₂ : ℝ, s * (dV₂ - dV₁) < p₁ - p₂ → ceoPayoff s dV₂ p₂ < ceoPayoff s dV₁ p₁) ∧
      ceoPayoff (1 / 1000) 1000 0 < ceoPayoff (1 / 1000) 0 2,
    verdict := .proved small_stake_prefers_perks },
  { id := "ch09.short-term-stock", chapter := .ch 9, section_ := "Ownership, Possession, and Control",
    text := "Stock paid as a reward for short-term results makes cutting costs more lucrative than investing for long-term value.",
    kind := .argument,
    reading := "Pay is k > 0 times the short-term result; cutting costs scores higher in the short term than investing. Long-term value does not enter pay.",
    prop := ∀ k cutShort investShort : ℝ, 0 < k → investShort < cutShort → k * investShort < k * cutShort,
    verdict := .proved short_term_pay },
  { id := "ch09.founders-vs-board", chapter := .ch 9, section_ := "Ownership, Possession, and Control",
    text := "In early startups founders usually have both ownership and possession; most conflicts are between ownership and control, that is, founders against investors on the board.",
    kind := .argument,
    reading := "Investors also own and founders also sit on the board, so the two groups are not split by ownership and control as defined. Read 'control' as holding the board majority. A model (the seat counts are illustrative, not the book's): on a three-seat board with two investor seats, founders own and possess but lack control.",
    prop := typicalStartup.owns .founder ∧ typicalStartup.possesses .founder ∧
      typicalStartup.owns .investor ∧ ¬typicalStartup.possesses .investor ∧
      0 < startupSeats .founder ∧ ¬majority startupSeats .founder ∧ majority startupSeats .investor,
    verdict := .witnessed founders_vs_board,
    note := "Consistent under the majority reading. Strictly, in the book's own allocation what separates founders from investors is possession; both groups own and both sit on the board." },
  { id := "ch09.ipo-divergence", chapter := .ch 9, section_ := "Ownership, Possession, and Control",
    text := "Conflict grows as interests diverge: a board member may want a quick IPO to score a win for his fund while founders prefer to stay private and grow.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch09.small-board-figures", chapter := .ch 9, section_ := "Ownership, Possession, and Control",
    text := "The smaller the board, the easier it is to communicate and agree; three is ideal, five is the most for a private company, and public boards average nine.",
    kind := .numeric,
    reading := "The three sizes are recorded as given; the book prints no figure derived from them. For scale only: n directors have n(n − 1)/2 pairwise channels (3 for three, 10 for five, 36 for nine), and each of n equal directors holds 1/n of the vote.",
    prop := True, verdict := .premise,
    note := "The figures agree with each other: three is within the cap of five, and nine is above it, as the public-company exception requires." },
  { id := "ch09.small-board-tradeoff", chapter := .ch 9, section_ := "Ownership, Possession, and Control",
    text := "A small board's effectiveness also lets it forcefully oppose management; a huge board gives whoever runs the organization free rein.",
    kind := .argument,
    reading := "Oversight eff(n) falls strictly as the board grows; management's free rein is 1 − eff(n). We show no size maximizes both.",
    prop := ∀ eff : ℕ → ℝ, StrictAnti eff → ¬∃ n, ∀ k, eff k ≤ eff n ∧ 1 - eff k ≤ 1 - eff n,
    verdict := .proved no_size_best_for_both,
    note := "The book sees the trade-off and chooses oversight; 'ideal' means ideal for oversight, not for a manager's freedom." },
  { id := "ch09.three-is-ideal", chapter := .ch 9, section_ := "Ownership, Possession, and Control",
    text := "In the boardroom less is more; a board of three is ideal.",
    kind := .argument,
    reading := "'Less is more' read as: effectiveness falls strictly with size. 'Ideal' read as: best among allowed sizes. As worded, every size from one up is allowed.",
    prop := threeIdealIfSmallerBetter,
    verdict := .repaired threeIdealWithConstraints threeIdeal_refuted threeIdeal_repaired,
    flaw := some .nonSequitur, minor := true,
    note := "'Less is more' alone would favor a board of one. With the chapter's floor (founders and investors both sit) and an odd size to avoid ties, three is the smallest workable board." },
  { id := "ch09.public-boards", chapter := .ch 9, section_ := "Ownership, Possession, and Control",
    text := "Government regulations effectively force public companies to have larger boards; the average is nine members.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch09.huge-board", chapter := .ch 9, section_ := "Ownership, Possession, and Control",
    text := "A board of dozens exercises no effective oversight; it only covers for the microdictator who runs the organization.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  -- On the bus or off the bus
  { id := "ch09.full-time-rule", chapter := .ch 9, section_ := "On the Bus or Off the Bus",
    text := "Everyone involved with your company should be full-time, though outside lawyers and accountants are exceptions; the decision is binary: on the bus or off.",
    kind := .normative,
    reading := "Read 'on the bus' as being brought into the company. Outside professionals are involved but not on board. The rule: everyone on board is full-time.",
    prop := ∃ (P : Type) (involved onBoard fullTime : P → Prop),
      (∀ p, onBoard p → fullTime p) ∧ ∃ p, involved p ∧ ¬onBoard p,
    verdict := .witnessed bus_rule_with_vendors,
    note := "With that reading the binary and the exceptions agree; consultants and part-timers fall on the 'off' side." },
  { id := "ch09.no-stake-misaligned", chapter := .ch 9, section_ := "On the Bus or Off the Bus",
    text := "Anyone without stock options or a regular salary from the company is fundamentally misaligned: at the margin they claim value now instead of creating it later.",
    kind := .argument,
    reading := "Two actions: claim (more now, less added to the company later) or create (less now, more later). Payoff = now + e × later, with e the person's equity share. With e = 0 claiming always wins; creating wins once e times the extra later value covers the extra pay now.",
    prop := ∀ n₁ l₁ n₂ l₂ : ℝ, n₂ < n₁ → l₁ < l₂ →
      actPayoff 0 n₂ l₂ < actPayoff 0 n₁ l₁ ∧
      ∀ e : ℝ, n₁ - n₂ ≤ e * (l₂ - l₁) → actPayoff e n₁ l₁ ≤ actPayoff e n₂ l₂,
    verdict := .proved no_stake_claims_now },
  { id := "ch09.remote-work", chapter := .ch 9, section_ := "On the Bus or Off the Bus",
    text := "Consultants and part-time employees don't work; even remote work should be avoided, since misalignment creeps in when colleagues are not together full-time.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch09.salary-clause", chapter := .ch 9, section_ := "On the Bus or Off the Bus",
    text := "Lacking both options and a salary means misalignment; yet the next section says any cash, salary included, is about the present.",
    kind := .argument,
    reading := "The first is a necessary condition for alignment; the second says cash alone does not align. We check both hold in one model, with only option holders aligned.",
    prop := ∃ (W : Type) (opt sal al : W → Prop),
      (∀ w, al w → opt w ∨ sal w) ∧ (∀ w, ¬opt w → ¬al w) ∧ ∃ w, sal w ∧ ¬opt w,
    verdict := .witnessed salary_clause_and_cash,
    note := "No contradiction, but under the cash section's view the 'or a regular salary' clause does no work: a salaried person without equity is still oriented to the present. The bus test is weaker than the test the chapter argues for next." },
  -- Cash is not king
  { id := "ch09.ceo-pay-pattern", chapter := .ch 9, section_ := "Cash Is Not King",
    text := "Across hundreds of startups, a company does better the less it pays its CEO.",
    kind := .empirical, reading := "An observed pattern; recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "The data come from the author's own portfolio and are not shown." },
  { id := "ch09.pay-cap-from-pattern", chapter := .ch 9, section_ := "Cash Is Not King",
    text := "So no CEO of an early-stage, venture-backed startup should get more than $150,000 a year in salary.",
    kind := .argument,
    reading := "Each company has a founder's conviction c that sets pay g(c). The pattern: across companies, lower pay goes with a better outcome. The advice needs the causal claim: cutting a given CEO's pay improves that company.",
    prop := capFromPattern,
    verdict := .repaired cutHelpsIfIncentive capFromPattern_refuted cutHelpsIfIncentive_holds,
    flaw := some .nonSequitur, minor := true,
    note := "A cross-company pattern alone cannot justify a cap, since founder conviction could drive both low pay and success. The book adds the causal story (high pay breeds defense of the status quo), and the $150,000 figure itself is not derived." },
  { id := "ch09.pay-figures", chapter := .ch 9, section_ := "Cash Is Not King",
    text := "A CEO who collects $300,000 a year risks becoming more like a politician than a founder.",
    kind := .numeric,
    reading := "Recorded as an assumption; the book prints no arithmetic to recompute. The example is double the $150,000 cap.",
    prop := True, verdict := .premise },
  { id := "ch09.high-pay-status-quo", chapter := .ch 9, section_ := "Cash Is Not King",
    text := "High pay leads a CEO to defend the status quo along with his salary; a cash-poor CEO focuses on raising the value of the whole company.",
    kind := .argument,
    reading := "A CEO with salary S and stake s chooses a safe plan (keeps his job, value Vs) or a bold one (keeps his job with chance q, value Vb). He prefers safe exactly when s·(Vb − Vs) < (1 − q)·S.",
    prop := ∀ S s q Vs Vb : ℝ, prefersSafe S s q Vs Vb ↔ s * (Vb - Vs) < (1 - q) * S,
    verdict := .proved status_quo_threshold,
    note := "Valid in this model: raising S strengthens the pull to the status quo whenever q < 1." },
  { id := "ch09.levie", chapter := .ch 9, section_ := "Cash Is Not King",
    text := "Box's CEO Aaron Levie paid himself less than anyone else and lived near the office on a mattress; employees copied his commitment.",
    kind := .empirical, reading := "Anecdote; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch09.lowest-or-highest", chapter := .ch 9, section_ := "Cash Is Not King",
    text := "A CEO can set the standard by taking the lowest salary, or the same way by taking the highest, so long as it is modest; that caps cash pay for everyone.",
    kind := .argument,
    reading := "A ceiling: no one earns more than the CEO. If the CEO draws the highest salary and it is at most a modest M, everyone's cash pay is at most M. The lowest salary sets no such cap: a model where the CEO earns least and someone earns more.",
    prop := (∀ (E : Type) (pay : E → ℝ) (ceo : E) (M : ℝ), payCeiling pay ceo → pay ceo ≤ M →
        ∀ e, pay e ≤ M) ∧
      ∃ pay : Bool → ℝ, (∀ e, pay true ≤ pay e) ∧ ¬payCeiling pay true,
    verdict := .proved lowest_vs_highest,
    note := "The two policies work differently: the lowest salary signals commitment (the Levie case), the highest modest salary caps others. 'The same thing' holds only as 'setting an example on pay'." },
  { id := "ch09.cash-ranking", chapter := .ch 9, section_ := "Cash Is Not King",
    text := "Cash offers pure optionality but is about the present; a cash bonus is slightly better than salary because it depends on results; incentive pay still rewards the short term.",
    kind := .framework,
    reading := "Two features from the book: tied to the future (only equity) and contingent on results (bonus and equity). Ranked by future link first, then contingency: salary 0, bonus 1, equity 3. The model shows the book's order is coherent.",
    prop := compRank .salary < compRank .bonus ∧ compRank .bonus < compRank .equity,
    verdict := .witnessed comp_order },
  -- Vested interests
  { id := "ch09.equity-orients-future", chapter := .ch 9, section_ := "Vested Interests",
    text := "Equity is the one form of compensation that can effectively orient people toward creating future value.",
    kind := .argument,
    reading := "Recorded as an assumption: among the book's three forms (salary, bonus, equity) only equity is tied to future value, which rests on the book's premise that any cash is about the present. Pay outside this list, such as cash deferred and tied to long-run value, is ruled out only by that premise.",
    prop := True, verdict := .premise },
  { id := "ch09.equal-or-unequal", chapter := .ch 9, section_ := "Vested Interests",
    text := "Equal shares seem arbitrary and unfair; unequal shares seem just as unfair; no ownership formula avoids resentment.",
    kind := .argument,
    reading := "Recorded as an assumption: equal splits seem unfair and unequal splits seem unfair. Given both, every split seems unfair, since every split is equal or unequal (a valid dilemma, theorem every_split_unfair); Lean adds nothing beyond that step.",
    prop := True, verdict := .premise,
    note := "The force rests on the two perception premises, not on the logic." },
  { id := "ch09.risk-vs-contribution", chapter := .ch 9, section_ := "Vested Interests",
    text := "Early employees get the most equity because they take more risk, but later ones may be more crucial; perfect fairness in ownership is impossible.",
    kind := .argument,
    reading := "Perfect fairness: shares rise with risk taken and with contribution. If one person took more risk and the other contributes more, no split meets both.",
    prop := ∀ (P : Type) (risk contrib share : P → ℝ) (a b : P), risk b < risk a → contrib a < contrib b →
      ¬(monotoneIn risk share ∧ monotoneIn contrib share),
    verdict := .proved no_split_fair_on_both },
  { id := "ch09.ebay-facebook", chapter := .ch 9, section_ := "Vested Interests",
    text := "An early eBay secretary might have made 200 times more than her later boss; Facebook's 2005 wall painter got stock worth $200 million, a 2010 engineer perhaps $2 million.",
    kind := .numeric,
    reading := "Recorded as given; the book prints no ratio to recompute. For scale only: the Facebook pair implies a 100-fold gap.",
    prop := True, verdict := .premise },
  { id := "ch09.keep-stakes-private", chapter := .ch 9, section_ := "Vested Interests",
    text := "Since perfect fairness is impossible, founders should keep ownership details secret; a company-wide list of stakes would be like a bomb.",
    kind := .argument,
    reading := "Advice, recorded as an assumption. The reasoning behind it is a one-step propositional inference (theorem secrecy_and_resentment): if resentment arises exactly when a split seems unfair and is disclosed, and every split seems unfair, then resentment arises exactly when the split is disclosed. 'Secret' here means confidential, not the Ch 8 sense.",
    prop := True, verdict := .premise },
  { id := "ch09.paypal-consultant", chapter := .ch 9, section_ := "Vested Interests",
    text := "A PayPal consultant hired to negotiate deals negotiated only his own $5,000-a-day cash fee and refused stock options.",
    kind := .empirical, reading := "Anecdote; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch09.equity-unattractive", chapter := .ch 9, section_ := "Vested Interests",
    text := "Most people don't want equity: it is not liquid, it is tied to one company, and it is worthless if the company fails.",
    kind := .empirical, reading := "Recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch09.equity-better-yet-unwanted", chapter := .ch 9, section_ := "Vested Interests",
    text := "Startups can offer something better than high salaries, part ownership, though most people don't want it; equity is powerful because of those limits.",
    kind := .argument,
    reading := "'Better' read as better for alignment. Model of ten people: one prefers equity and is committed; most prefer cash.",
    prop := ∃ (prefersEquity : Fin 10 → Bool) (committed : Fin 10 → Prop),
      (Finset.univ.filter (fun w => prefersEquity w = true)).card < 5 ∧
      (∀ w, prefersEquity w = true → committed w) ∧ ∃ w, prefersEquity w = true,
    verdict := .witnessed equity_screens,
    note := "Consistent: equity works as a screen, so being unwanted by most is part of the point." },
  { id := "ch09.equity-reveals-commitment", chapter := .ch 9, section_ := "Vested Interests",
    text := "Anyone who prefers part ownership to cash reveals a preference for the long term and a commitment to raising the company's future value.",
    kind := .argument,
    reading := "A person takes equity over cash C when δ·V > C, with δ the value today of a dollar at payout (patience) and V the expected payout (optimism). 'Reveals a preference for the long term' read as: whoever takes equity is more patient than whoever takes cash.",
    prop := revealsPatience,
    verdict := .repaired revealsPatienceSameBeliefs revealsPatience_refuted revealsPatienceSameBeliefs_holds,
    flaw := some .nonSequitur,
    note := "The choice reveals the product δ·V, not patience: an impatient optimist takes equity and a patient pessimist takes cash. It shows more patience only among people with the same expectations. It shows nothing about commitment to effort; a free rider can prefer equity too." },
  -- Extending the founding
  { id := "ch09.dylan", chapter := .ch 9, section_ := "Extending the Founding",
    text := "Dylan: he who is not busy being born is busy dying; if so, being born can go on, at least poetically.",
    kind := .normative, reading := "A quotation used as a figure of speech; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "ch09.two-foundings", chapter := .ch 9, section_ := "Extending the Founding",
    text := "The founding moment happens only once; in a second sense the founding lasts as long as the company creates new things, ends when creation stops, and might be extended indefinitely.",
    kind := .argument,
    reading := "Sense 1: the founding moment is step 0 only. Sense 2: the founding period lasts through t while the company has been creating at every step up to t.",
    prop := (∀ t t', foundingMoment t → foundingMoment t' → t = t') ∧
      (∃ creating : ℕ → Prop, ∀ t, foundingPeriod creating t) ∧
      ∀ (creating : ℕ → Prop) (s : ℕ), ¬creating s → ∀ t, s ≤ t → ¬foundingPeriod creating t,
    verdict := .proved two_foundings,
    note := "No equivocation: the book announces the second sense. Thiel's law uses sense 1; the extended founding (sense 2) is about openness to invention, not about resetting the founding rules." },
  { id := "ch09.consistent", chapter := .ch 9, section_ := "Extending the Founding",
    text := "The premises the chapter's arguments use can all hold together.",
    kind := .argument,
    reading := "One model: a flaw that is hard to correct and, with no crisis, never fixed; board effectiveness falling with size, with three best under the seating constraints; investors holding the board majority; partner screening; and the equal/unequal unfairness premises.",
    prop := ∃ (h : History) (eff : ℕ → ℝ) (q sc si : ℝ) (seemsUnfair : (Bool → ℝ) → Prop),
      hardToCorrect h ∧ h.flawed 0 ∧ (∀ t, ¬h.crisis t) ∧ (∀ t, h.flawed t) ∧
      StrictAnti eff ∧ idealSize eff (fun k => 2 ≤ k ∧ k % 2 = 1) 3 ∧
      ¬majority startupSeats .founder ∧ majority startupSeats .investor ∧
      0 ≤ q ∧ q ≤ 1 ∧ si ≤ sc ∧ 0 < q * sc + (1 - q) * si ∧
      (∀ s : Bool → ℝ, (∀ a b, s a = s b) → seemsUnfair s) ∧
      (∀ s : Bool → ℝ, ¬(∀ a b, s a = s b) → seemsUnfair s),
    verdict := .witnessed ch09_consistent }
]

end ZeroToLean.Ch09
