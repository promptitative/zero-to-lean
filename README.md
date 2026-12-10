<p align="center"><a href="https://zerotolean.promptitative.com"><img src="site/img/card.png" alt="Zero to Lean: all 845 claims of Zero to One, one mark each, one row per chapter, coloured by what Lean found. 52 flaws, 20 major." width="100%"></a></p>

<h1 align="center">Zero to Lean</h1>

<p align="center"><b>Every claim in Peter Thiel's <i>Zero to One</i>, written in Lean and checked.</b></p>

<p align="center">
<a href="https://zerotolean.promptitative.com"><img alt="Site" src="https://img.shields.io/badge/site-zerotolean.promptitative.com-dc3f12?style=flat-square"></a>
<img alt="Lean 4.36" src="https://img.shields.io/badge/Lean-4.36-1f3fae?style=flat-square">
<img alt="12,597 lines of Lean" src="https://img.shields.io/badge/Lean-12%2C597%20lines-1f3fae?style=flat-square">
<img alt="561 theorems, 0 sorry" src="https://img.shields.io/badge/theorems-561%2C%200%20sorry-1f3fae?style=flat-square">
<a href="LICENSE"><img alt="MIT" src="https://img.shields.io/badge/licence-MIT-555?style=flat-square"></a>
</p>

<p align="center">
<a href="https://zerotolean.promptitative.com">Read the findings</a> ·
<a href="https://zerotolean.promptitative.com/#claims">Browse all 845 claims</a> ·
<a href="REPORT.md">The full report</a> ·
<a href="#run-it">Run it</a>
</p>

---

*Zero to One* is a book of arguments: competition is for losers, start small and monopolize, you are not a lottery ticket. We wrote each argument as Lean, the language mathematicians use to have a computer check proofs. Then we asked which ones follow from what the book says.

Most of them do. 52 don't, as written. In 20 of those the gap matters: one is a contradiction, two rest on survivors only, and the rest skip a step the book never fills. For every one, a nearby version with the missing assumption added is proved, so you can see exactly what it would take.

## What we found

### The seven questions contradict themselves

<img src="site/img/findings/ch13.one-mistake-vs-five-or-six.png" alt="Finding card: The seven questions contradict themselves" width="100%">

Chapter 13 says getting five or six of the seven questions right "might work". A few lines later it says any one mistake "is enough to doom your company". A company with six right has made one mistake. Lean proves no scorecard satisfies both sentences. Read "is enough to doom" as "can doom" and the rest is consistent. [`Ch13.lean`](ZeroToLean/Ch13.lean)

### Tesla, 7 for 7: a rule built on one survivor

<img src="site/img/findings/ch13.tesla-instructive.png" alt="Finding card: Tesla, 7 for 7" width="100%">

"Nail all seven and you'll succeed" is shown on failed cleantech companies and one success, all graded after the outcome was known. A company with seven good answers that failed would break the rule, and the chapter never looks for one. Chapter 6 defends planning the same way, with planners who won. [`Ch13.lean`](ZeroToLean/Ch13.lean), [`Ch06.lean`](ZeroToLean/Ch06.lean)

### More, each checked

| | |
|---|---|
| **Serial founders don't rule out luck** | "If success were luck, serial entrepreneurs wouldn't exist" depends on how many founders try and how often anyone wins. With 100 founders and a 1-in-10 success rate, pure luck makes a two-time winner more likely than not. [`Ch06.lean`](ZeroToLean/Ch06.lean) |
| **"Capitalism and competition are opposites"** | Competition removes economic profit, not the normal return, so a competitive firm that reinvests still grows its capital. *Profit* is used in two senses. [`Ch03.lean`](ZeroToLean/Ch03.lean) |
| **Creative destruction** | "Better monopolies keep replacing incumbents" shows no monopoly stops progress for good. It does not show they don't slow it first. Lean gives a counter-model. [`Ch03.lean`](ZeroToLean/Ch03.lean) |
| **"Start small"** | "Every startup is small; every monopoly dominates its market; therefore start in a small market." The premises are about different times. [`Ch05.lean`](ZeroToLean/Ch05.lean) |
| **Microsoft vs Google** | Fought, then overtaken by Apple, so the fight did it? Chapter 3 credits iOS instead. [`Ch04.lean`](ZeroToLean/Ch04.lean) |
| **The missing box in Secrets** | Easy / hard / impossible leaves out ideas that are easy yet believed by few, which is where the chapter's own Airbnb example sits. [`Ch08.lean`](ZeroToLean/Ch08.lean) |
| **HP's rise and fall** | The printed values fit the 2000 bubble as well as they fit invention. [`Ch08.lean`](ZeroToLean/Ch08.lean) |
| **Equity reveals optimism × patience** | It doesn't reveal patience on its own, and it reveals nothing about commitment. [`Ch09.lean`](ZeroToLean/Ch09.lean) |
| **The two likeliest futures** | The Conclusion never compares takeoff with recurring collapse. [`Conclusion.lean`](ZeroToLean/Conclusion.lean) |
| **Small slips** | 19 Instagrams at $78M is $1,482M, short of a $1.5B fund, so 20 are needed. Warby Parker's lifetime value is counted as revenue after being defined as profit. Solar efficiency, capped at 100%, is compared with uncapped chip growth. Fermat's Last Theorem is stated without "positive" (0³ + 1³ = 1³). |

Every finding, with the book's words, the check it fails and what would fix it, is on [the site](https://zerotolean.promptitative.com). [REPORT.md](REPORT.md) lists all 845 claims.

## How it works

Each statement in the book becomes one `Claim` ([`Core.lean`](ZeroToLean/Core.lean)): the claim in plain words, the *reading* (how the words were turned into logic, which is where you can disagree), the Lean proposition, and a verdict. A verdict that says something holds or fails has to carry the Lean proof, so the report cannot say anything Lean did not check.

| Verdict | Count | Meaning |
|---|---|---|
| `proved` | 194 | follows from the premises written in the file |
| `computed` | 61 | the book's printed figures, recomputed |
| `witnessed` | 145 | a model exists where it holds: coherent, not shown true |
| `repaired` | 52 | false as stated; a nearby version, usually with the missing assumption added, is proved |
| `premise` | 393 | history, data or advice: recorded as an assumption, not checkable by logic |

Every flaw names its kind (non sequitur, equivocation, false dilemma, survivorship bias and so on), and `Report.lean` refuses to run if a flaw and its verdict disagree. Each chapter ends with one model in which all of its premises hold at once, so no chapter contradicts itself outright. After the first pass, an independent referee pass read every flagged flaw against the book. It dropped the ones that attacked views Thiel reports in order to reject, and it relabelled "proofs" that only showed a claim could hold.

## Run it

```sh
lake exe cache get      # Mathlib binaries (first time only)
lake build              # checks every proof
./tools/audit.sh        # fails on sorry, admit, native_decide or any non-standard axiom
lake exe report         # rewrites REPORT.md and site/data from the ledger
python3 tools/site_data.py
```

Lean 4.36.0 with Mathlib v4.36.0. The whole ledger rests only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`); [`Audit.lean`](Audit.lean) prints them.

## What's in the repo

| Path | |
|---|---|
| `ZeroToLean/Core.lean` | the `Claim` ledger, verdicts and flaw kinds |
| `ZeroToLean/Preface.lean` … `Ch14.lean`, `Conclusion.lean` | one file per chapter: concepts, theorems, then the ledger |
| `ZeroToLean/CrossChapter.lean` | statements from different chapters checked against each other |
| `Report.lean`, `tools/` | the report generator, the audit and the site data |
| `site/` | the findings site (static, no tracking) |

## Limits

A formalization is only as good as its readings. Every claim's `reading` says what was assumed, and the contested flaws carry both the literal and the charitable version. Lean checks the proofs about our formalization, not the book itself. The 393 premises (46%) are history, data and advice that logic cannot check; they are recorded so the arguments that use them can be. A few date checks use facts from outside the book, and their readings say so. The book is not included: claims are paraphrased, with short quotations for commentary.

Found a reading you think is unfair? Open an issue with the claim id.

## Licence

MIT for the code, tools and site. *Zero to One* is © its authors and is not part of this repository.

---

Made with Lean, coffee and AI by [promptitative](https://github.com/promptitative).
