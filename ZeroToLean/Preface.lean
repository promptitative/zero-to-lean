import Mathlib
import ZeroToLean.Core

/-!
# Preface: Zero to One

Concepts: the uniqueness of each business moment, 0 → 1 against 1 → n, technology as
"miracles", diminishing returns to fine-tuning, and the paradox that entrepreneurship has
no formula.
-/

namespace ZeroToLean.Preface

/-! ## 0 → 1 and 1 → n -/

/-- An act either makes something that did not exist (0 → 1) or adds more of something
that exists (1 → n). `new` is the only thing the book uses to tell them apart. -/
structure Act (Thing : Type) where
  output : Thing

/-- Vertical progress: the output is not among what already exists. -/
def zeroToOne {T : Type} (existing : Set T) (a : Act T) : Prop := a.output ∉ existing

/-- Horizontal progress: the output copies something that exists. -/
def oneToN {T : Type} (existing : Set T) (a : Act T) : Prop := a.output ∈ existing

/-- The split is a partition: every act is exactly one of the two. -/
theorem zero_or_n {T : Type} (existing : Set T) (a : Act T) :
    (zeroToOne existing a ∨ oneToN existing a) ∧ ¬(zeroToOne existing a ∧ oneToN existing a) := by
  unfold zeroToOne oneToN
  constructor
  · by_cases h : a.output ∈ existing <;> simp [h]
  · intro ⟨h1, h2⟩; exact h1 h2

/-- Each moment happens once: a copy of a past success is not a new act. -/
theorem copy_is_not_new {T : Type} (existing : Set T) (past : T) (hp : past ∈ existing)
    (a : Act T) (hcopy : a.output = past) : ¬zeroToOne existing a := by
  unfold zeroToOne; rw [hcopy]; exact not_not.mpr hp

/-! ## "No formula for success"

The book: every innovation is new, so no authority can prescribe in concrete terms how to
innovate. Read a *formula* as a known procedure from situations to outputs. Read *new* as
"not reachable from what is known". Then the paradox is a theorem, but only because "new"
is defined against what is known: the argument is valid and definitional. -/

/-- What can be produced by running some known procedure on some situation. -/
def reachable {S T : Type} (known : Set (S → T)) : Set T :=
  {x | ∃ f ∈ known, ∃ s, f s = x}

theorem no_formula {S T : Type} (known : Set (S → T)) (f : S → T) (hf : f ∈ known) (s : S) :
    f s ∈ reachable known := ⟨f, hf, s, rfl⟩

/-- No known formula produces an output that is new relative to the known formulas. -/
theorem formula_never_innovates {S T : Type} (known : Set (S → T)) (f : S → T)
    (hf : f ∈ known) (s : S) : ¬(f s ∉ reachable known) :=
  fun h => h (no_formula known f hf s)

/-- The meta-advice "think from first principles" is consistent with the paradox only if it is
not itself a formula. A heuristic that narrows the options to a set with more than one
element does not prescribe an output. -/
def prescribes {S T : Type} (h : S → Set T) : Prop := ∀ s, ∃ x, h s = {x}

theorem heuristic_not_formula : ¬prescribes (fun (_ : Unit) => (Set.univ : Set Bool)) := by
  intro h
  obtain ⟨x, hx⟩ := h ()
  have ht : (true : Bool) ∈ ({x} : Set Bool) := hx ▸ Set.mem_univ true
  have hf : (false : Bool) ∈ ({x} : Set Bool) := hx ▸ Set.mem_univ false
  simp at ht hf
  exact absurd (ht.symm.trans hf) (by decide)

/-! ## Fine-tuning runs out

"What happens when we've gained everything to be had from fine-tuning the old lines of
business?" This assumes that the gains from fine-tuning add up to a finite total, an
empirical assumption the text does not argue. The two theorems below mark the line: with
constant gains the total never stops growing; with gains that shrink geometrically, it is
bounded. -/

/-- If every stream of fine-tuning gains had a bounded total. False: see below. -/
def fineTuningRunsOut : Prop :=
  ∀ g : ℕ → ℝ, (∀ n, 0 ≤ g n) → ∃ B, ∀ N, ∑ i ∈ Finset.range N, g i ≤ B

theorem fineTuning_unbounded : ¬fineTuningRunsOut := by
  intro h
  obtain ⟨B, hB⟩ := h (fun _ => 1) (fun _ => zero_le_one)
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have := hB N
  simp at this
  linarith

/-- With diminishing gains (each at most `c * r^n`, `r < 1`), the total is bounded. -/
def fineTuningRunsOutIfDiminishing : Prop :=
  ∀ (g : ℕ → ℝ) (c r : ℝ), 0 ≤ c → 0 ≤ r → r < 1 → (∀ n, 0 ≤ g n) → (∀ n, g n ≤ c * r ^ n) →
    ∀ N, ∑ i ∈ Finset.range N, g i ≤ c / (1 - r)

theorem fineTuning_capped : fineTuningRunsOutIfDiminishing := by
  intro g c r hc hr0 hr1 _ hg N
  calc ∑ i ∈ Finset.range N, g i ≤ ∑ i ∈ Finset.range N, c * r ^ i :=
        Finset.sum_le_sum fun i _ => hg i
    _ = c * ∑ i ∈ Finset.range N, r ^ i := by rw [Finset.mul_sum]
    _ ≤ c * (1 / (1 - r)) := by
        apply mul_le_mul_of_nonneg_left _ hc
        rw [geom_sum_eq (ne_of_lt hr1)]
        have h1 : 0 < 1 - r := by linarith
        have hpow : 0 ≤ r ^ N := pow_nonneg hr0 N
        rw [show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
          rw [← neg_div_neg_eq]; ring_nf]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1)
    _ = c / (1 - r) := by ring

/-! ## Miracles

"We need hundreds or thousands of miracles", then "humans can work miracles; we call them
technology". In the first sentence a miracle is something unlikely. In the second it is a
human capacity that can be used again and again. The passage makes the shift openly, as
wordplay; its real claim is that technology is such a repeatable capacity. The two theorems
show why the second sense is the one that comforts. -/

/-- Sense 1: each needed miracle is an independent event with chance `ε < 1`. Then needing
many of them is cause for despair, not comfort: the chance of getting all 100 is tiny. -/
def miraclesAsLongShots : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 → (1 : ℝ) / 2 ≤ ε ^ 100

theorem longShots_refuted : ¬miraclesAsLongShots := by
  intro h
  have := h (1 / 2) (by norm_num) (by norm_num)
  norm_num at this

/-- Sense 2: a miracle is a repeatable capacity. If each attempt works with chance `p > 0`,
enough attempts make failure as unlikely as you like. -/
def miraclesAsCapacity : Prop :=
  ∀ p δ : ℝ, 0 < p → p ≤ 1 → 0 < δ → ∃ k : ℕ, (1 - p) ^ k < δ

theorem capacity_holds : miraclesAsCapacity := by
  intro p δ hp hp1 hδ
  exact exists_pow_lt_of_lt_one hδ (by linarith)

/-! ## Technology does more with less -/

/-- Technology: a method that gets more output from the same input. -/
def isTechnology (old new : ℝ → ℝ) : Prop := ∀ x > 0, old x < new x

theorem technology_example : isTechnology (fun x => x) (fun x => 2 * x) := by
  intro x hx; simp; linarith

/-! ## The ledger -/

open ZeroToLean in
def ledger : List Claim := [
  { id := "pre.every-moment-once", chapter := .preface, section_ := "Preface",
    text := "Every moment in business happens only once; the next Bill Gates will not build an operating system.",
    kind := .empirical,
    reading := "A forecast about who will build what; recorded as an assumption. The only part Lean can state, that a copy of something that exists is not new (copy_is_not_new), holds by definition and does not capture the forecast.",
    prop := True, verdict := .premise },
  { id := "pre.copying-is-not-learning", chapter := .preface, section_ := "Preface",
    text := "If you are copying these founders, you are not learning from them.",
    kind := .argument,
    reading := "Recorded as an assumption. 'Learning' is not modelled. That a copy of what these founders made is not a 0 → 1 act (copy_is_not_new) holds by definition and says nothing about learning.",
    prop := True, verdict := .premise },
  { id := "pre.zero-to-one-vs-one-to-n", chapter := .preface, section_ := "Preface",
    text := "Making something new takes the world from 0 to 1; adding more of something familiar takes it from 1 to n.",
    kind := .framework,
    reading := "Recorded as an assumption (the book's definition). Read as 'the output is not among existing things' against 'it is', the two kinds split every act by construction (zero_or_n): a tautology, so nothing is proved.",
    prop := True, verdict := .premise,
    note := "The book never says how new is new enough, so the line between improvement and invention is left to judgement." },
  { id := "pre.companies-must-create", chapter := .preface, section_ := "Preface",
    text := "Unless American companies invest in creating new things, they will fail in the future however big their profits are today.",
    kind := .empirical, reading := "A forecast; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "pre.fine-tuning-runs-out", chapter := .preface, section_ := "Preface",
    text := "We will eventually gain everything to be had from fine-tuning old lines of business.",
    kind := .empirical,
    reading := "The question presupposes that gains from fine-tuning old businesses diminish until they run out; recorded as an assumption.",
    prop := True, verdict := .premise,
    note := "The question assumes that fine-tuning old businesses has diminishing returns. That is an unargued empirical assumption, not a faulty inference. With constant gains the total is unbounded (fineTuning_unbounded); with geometric decay, each gain at most c·rⁿ, it is capped at c/(1−r) (fineTuning_capped)." },
  { id := "pre.best-practices-dead-ends", chapter := .preface, section_ := "Preface",
    text := "Today's best practices lead to dead ends; the best paths are new and untried.",
    kind := .normative, reading := "Recorded as the book's thesis.",
    prop := True, verdict := .premise },
  { id := "pre.miracles", chapter := .preface, section_ := "Preface",
    text := "We need hundreds or thousands of miracles; this is not depressing because humans can work miracles, which we call technology.",
    kind := .empirical,
    reading := "Recorded as an assumption: technology is a capacity humans can use again and again. Read that way, repeated attempts make success as sure as you like (capacity_holds); read as independent long shots, needing 100 would be hopeless (longShots_refuted).",
    prop := True, verdict := .premise,
    note := "Deliberate wordplay: the passage openly moves from 'seems like a miracle' to 'miracles we call technology'. Its real claim, that technology is a repeatable human capacity, is an empirical premise." },
  { id := "pre.technology-more-with-less", chapter := .preface, section_ := "Preface",
    text := "Technology is miraculous because it lets us do more with less.",
    kind := .definition,
    reading := "Technology: a method with more output than the old one for every positive input. Witness: doubling output; the definition is not empty.",
    prop := ∃ old new : ℝ → ℝ, isTechnology old new,
    verdict := .witnessed ⟨_, _, technology_example⟩ },
  { id := "pre.no-cosmic-catalog", chapter := .preface, section_ := "Preface",
    text := "Humans do not choose from a cosmic catalog of options given in advance; new technology rewrites the plan of the world.",
    kind := .empirical, reading := "A philosophical premise; recorded as an assumption.",
    prop := True, verdict := .premise },
  { id := "pre.no-formula", chapter := .preface, section_ := "Preface",
    text := "No formula for success can exist, because every innovation is new and unique.",
    kind := .argument,
    reading := "A formula is a known procedure; new means not reachable by known procedures.",
    prop := ∀ (S T : Type) (known : Set (S → T)) (f : S → T), f ∈ known → ∀ s, ¬(f s ∉ reachable known),
    verdict := .proved fun _ _ k f hf s => formula_never_innovates k f hf s,
    note := "Valid, but only because 'new' is defined relative to what known methods can reach. The argument shows a formula cannot be a sufficient condition; it says nothing against necessary conditions." },
  { id := "pre.first-principles-not-formula", chapter := .preface, section_ := "Preface",
    text := "Successful people find value in unexpected places by thinking from first principles instead of formulas.",
    kind := .argument,
    reading := "An illustration, not a proof: the meta-advice is consistent with 'no formula' only if it does not prescribe a single output. One toy heuristic that leaves two options open shows such advice can exist.",
    prop := ∃ h : Unit → Set Bool, ¬prescribes h,
    verdict := .witnessed ⟨_, heuristic_not_formula⟩,
    note := "The book escapes its own paradox only because its advice is not concrete. Later chapters that give sufficient conditions would reopen it; see the cross-chapter checks." }
]

end ZeroToLean.Preface
