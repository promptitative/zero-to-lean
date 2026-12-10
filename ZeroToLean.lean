import ZeroToLean.Core
import ZeroToLean.Preface
import ZeroToLean.Ch01
import ZeroToLean.Ch02
import ZeroToLean.Ch03
import ZeroToLean.Ch04
import ZeroToLean.Ch05
import ZeroToLean.Ch06
import ZeroToLean.Ch07
import ZeroToLean.Ch08
import ZeroToLean.Ch09
import ZeroToLean.Ch10
import ZeroToLean.Ch11
import ZeroToLean.Ch12
import ZeroToLean.Ch13
import ZeroToLean.Ch14
import ZeroToLean.Conclusion
import ZeroToLean.CrossChapter

namespace ZeroToLean

/-- Every claim in the ledger, in book order, then the cross-chapter checks. -/
def allClaims : List Claim :=
  Preface.ledger ++ Ch01.ledger ++ Ch02.ledger ++ Ch03.ledger ++ Ch04.ledger ++
  Ch05.ledger ++ Ch06.ledger ++ Ch07.ledger ++ Ch08.ledger ++ Ch09.ledger ++
  Ch10.ledger ++ Ch11.ledger ++ Ch12.ledger ++ Ch13.ledger ++ Ch14.ledger ++
  Conclusion.ledger ++ CrossChapter.ledger

end ZeroToLean
