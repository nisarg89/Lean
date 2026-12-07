import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicTaskExpansion
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# One fixed RAM command generating the bitonic comparator arrays

The command starts with zero-filled task and schedule arrays. It
computes the least power of two covering `sorter.copy.limit`, expands
sort/merge tasks on a last-in-first-out stack, and writes every pair
whose two endpoints are below the copy limit. It has no circuit or
copy-count parameter in its syntax. The source-level task-order proof
is in `HardnessStrongSpernerBitonicTaskExpansion`; the full physical
run and cost proof is a remaining leaf.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicStackRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBitonicTaskExpansion

private abbrev v (name : String) : Expr := .var name
private abbrev c (n : ℕ) : Expr := .lit n
private abbrev add (a b : Expr) : Expr := .add a b
private abbrev sub (a b : Expr) : Expr := .sub a b
private abbrev mul (a b : Expr) : Expr := .mul a b

/-- Append one task record to the physical stack. The tag codes are
0=sort, 1=merge, 2=compare, 3=cross. -/
def pushTask (tag level offset : Expr) : Com :=
  .seq (.store "schedule.stack.tag" (v "schedule.sp") tag)
    (.seq (.store "schedule.stack.level" (v "schedule.sp") level)
      (.seq (.store "schedule.stack.offset" (v "schedule.sp") offset)
        (.assign "schedule.sp"
          (add (v "schedule.sp") (c 1)))))

/-- Remove the top task and load its three fields. -/
def popTask : Com :=
  .seq (.assign "schedule.sp"
      (sub (v "schedule.sp") (c 1)))
    (.seq (.assign "schedule.tag"
        (.get "schedule.stack.tag" (v "schedule.sp")))
      (.seq (.assign "schedule.level"
          (.get "schedule.stack.level" (v "schedule.sp")))
        (.assign "schedule.offset"
          (.get "schedule.stack.offset" (v "schedule.sp")))))

/-- Compute `level = clog₂ K` and `power = 2^level` by repeated
doubling, including the zero-copy case. -/
def findScheduleLevel : Com :=
  .seq (.assign "schedule.level" (c 0))
    (.seq (.assign "schedule.power" (c 1))
      (.while
        (.lt (v "schedule.power")
          (v "sorter.copy.limit"))
        (.seq (.assign "schedule.power"
            (mul (v "schedule.power") (c 2)))
          (.assign "schedule.level"
            (add (v "schedule.level") (c 1))))))

/-- Store a candidate comparator if both of its endpoints survive
`restrictWires`. -/
def storeRestrictedPair : Com :=
  .ite (.lt (v "schedule.low")
      (v "sorter.copy.limit"))
    (.ite (.lt (v "schedule.high")
        (v "sorter.copy.limit"))
      (.seq (.store "sorter.schedule.low"
          (v "schedule.out") (v "schedule.low"))
        (.seq (.store "sorter.schedule.high"
            (v "schedule.out") (v "schedule.high"))
          (.assign "schedule.out"
            (add (v "schedule.out") (c 1)))))
      .skip)
    .skip

/-- Emit a complete layer in ascending `i` order. A tag of 2 means
the ordinary compare layer; a tag of 3 means the cross layer. -/
def emitLayerBody : Com :=
  .seq (.assign "schedule.low"
      (add (v "schedule.offset")
        (v "schedule.i")))
    (.seq (.ite (.eq (v "schedule.tag") (c 2))
        (.assign "schedule.high"
          (add (v "schedule.low")
            (v "schedule.half")))
        (.assign "schedule.high"
          (add (v "schedule.offset")
            (sub
              (sub
                (mul (c 2)
                  (v "schedule.half"))
                (c 1))
              (v "schedule.i")))))
      (.seq storeRestrictedPair
        (.assign "schedule.i"
          (add (v "schedule.i")
            (c 1)))))

def emitLayer : Com :=
  .seq (.assign "schedule.i" (c 0))
    (.while (.lt (v "schedule.i")
        (v "schedule.half"))
      emitLayerBody)

/-- A merge task is expanded by pushing its three children in reverse
execution order. -/
def expandMergeTask : Com :=
  .seq (pushTask (c 1)
      (v "schedule.childLevel")
      (add (v "schedule.offset")
        (v "schedule.half")))
    (.seq (pushTask (c 1)
        (v "schedule.childLevel")
        (v "schedule.offset"))
      (pushTask (c 2)
        (v "schedule.childLevel")
        (v "schedule.offset")))

/-- A sort task reuses the merge-child producer, discards its final
comparison task, and replaces that task by the cross layer and the two
recursive sorts. The resulting stack order is exactly the five-child
semantic expansion. -/
def expandSortTask : Com :=
  .seq expandMergeTask
    (.seq popTask
      (.seq (pushTask (c 3)
          (v "schedule.childLevel")
          (v "schedule.offset"))
        (.seq (pushTask (c 0)
            (v "schedule.childLevel")
            (add (v "schedule.offset")
              (v "schedule.half")))
          (pushTask (c 0)
            (v "schedule.childLevel")
            (v "schedule.offset")))))

/-- Process one popped task. For recursive tasks the stored level is
decremented before computing `half = 2^childLevel`; layer tasks retain
their level and compute `half = 2^level`. -/
def processTask : Com :=
  .ite (.lt (v "schedule.tag") (c 2))
    (.ite (.eq (v "schedule.level") (c 0))
      .skip
      (.seq (.assign "schedule.childLevel"
          (sub (v "schedule.level") (c 1)))
        (.seq (.assign "schedule.half"
            (.shiftl (c 1)
              (v "schedule.childLevel")))
          (.ite (.eq (v "schedule.tag") (c 0))
            expandSortTask expandMergeTask))))
    (.seq (.assign "schedule.half"
        (.shiftl (c 1)
          (v "schedule.level")))
      emitLayer)

/-- One fixed source program for the two comparator arrays. Its
precondition requires only correct lengths and zero contents, not
precomputed comparator data. -/
def scheduleSetup : Com :=
  .seq findScheduleLevel
    (.seq (.assign "schedule.sp" (c 0))
      (.seq (.assign "schedule.out" (c 0))
        (pushTask (c 0)
          (v "schedule.level") (c 0))))

def generateBitonicSchedule : Com :=
  .seq scheduleSetup
    (.while (.lt (c 0) (v "schedule.sp"))
      (.seq popTask processTask))

end StrongSpernerBitonicStackRAM
end FairDivision.FE.Hardness
