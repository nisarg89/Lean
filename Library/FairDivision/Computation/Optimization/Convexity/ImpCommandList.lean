import Lax808846Proofs.Imp

/-!
# The existing fixed-list IMP command fold

This definition is moved unchanged from SpernerCommonLPClassifierRAM so
literal parameter/frame producers can use the same source combinator
without importing the complete common-polyhedron classifier. Its original
namespace and declaration name are preserved for every existing caller.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerCommonLPClassifierRAM

open Lax808846Proofs.Imp

def commands (cs : List Com) : Com := cs.foldr Com.seq .skip

end FairDivision.FE.SpernerCommonLPClassifierRAM
