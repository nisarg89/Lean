import FastPhysicalScore
import LiteralPhysicalChunks

/-! Physical enumeration using the list score evaluator. -/

set_option autoImplicit false

namespace Physical

private def checkOneFast (r : R) (i j : K) (x : Ix (bd r) i) (y : Ix (bd r) j)
    (t : N) (points : List Rectangle.Point) : Bool :=
  let b := bd r
  let a := face b i x
  let a' := face b j y
  let p := activeCount b a
  let q := activeCount b a'
  let l := canonicalA p
  let z := canonicalB p q t
  let data := responseFor r i j x y t
  let sx := fastScore b (firstHead i j) a a' l z data.firstIndex data.firstMask
  let sy := if firstHead i j = secondHead i j ∧ data.firstIndex = data.secondIndex ∧
      data.firstMask = data.secondMask then sx
    else fastScore b (secondHead i j) a a' l z data.secondIndex data.secondMask
  decide (maskValid b (firstHead i j) data.firstIndex data.firstMask) &&
    decide (maskValid b (secondHead i j) data.secondIndex data.secondMask) &&
    points.any fun v => v.1 ≤ sx && v.2 ≤ sy

private theorem checkOneFast_eq (r : R) (i j : K) (x : Ix (bd r) i) (y : Ix (bd r) j)
    (t : N) (points : List Rectangle.Point) :
    checkOneFast r i j x y t points = checkOneCertified r i j x y t points := by
  unfold checkOneFast checkOneCertified
  dsimp only
  split
  · rename_i h
    rcases h with ⟨hf, hi, hm⟩
    simp only [fastScore_eq_literalScore, hf, hi, hm]
  · simp only [fastScore_eq_literalScore]

private def rowFast (r : R) (i j : K) (s : Rectangle.Row) : Bool :=
  allFin fun x : Ix (bd r) i =>
    allFin fun y : Ix (bd r) j =>
      overlapCheck (bd r) (face (bd r) i x) (face (bd r) j y) (fun t =>
        checkOneFast r i j x y t s.2)

private theorem rowFast_eq (r : R) (i j : K) (s : Rectangle.Row) :
    rowFast r i j s = rowCheckBool r i j s := by
  simp only [rowFast, rowCheckBool, checkOneFast_eq]

private def matchFast (i j : K) : List R → List Rectangle.Row → Bool
  | [], [] => true
  | r :: rs, s :: ss => rowFast r i j s && matchFast i j rs ss
  | _, _ => false

private theorem matchFast_eq (i j : K) (rs : List R) (ss : List Rectangle.Row) :
    matchFast i j rs ss = matchRowsBool i j rs ss := by
  induction rs generalizing ss with
  | nil => cases ss <;> rfl
  | cons r rs ih => cases ss <;> simp [matchFast, matchRowsBool, rowFast_eq, ih]

def fastChunk (i j : K) (c : Fin 15) : Bool :=
  matchFast i j ((roworder.drop (c.val * 8)).take 8)
    (((PairBound.certifiedRows i j).drop (c.val * 8)).take 8)

theorem matchCheck_of_fastChunks (i j : K)
    (hlen : (PairBound.certifiedRows i j).length = 113)
    (hchunks : ∀ c : Fin 15, fastChunk i j c = true) : matchCheck i j :=
  matchCheck_of_chunks i j hlen (fun c => by
    simpa only [fastChunk, matchFast_eq, chunkOK] using hchunks c)

end Physical
