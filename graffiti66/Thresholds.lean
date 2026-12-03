/- Integer arithmetic for the connected floor thresholds in Graffiti.pc #66.
   The accompanying proof reduces a hypothetical counterexample to these
   finite checks. The graph-theoretic lemmas are stated in the proof text. -/

namespace Graffiti66

def ceilDiv (numerator denominator : Nat) : Nat :=
  (numerator + denominator - 1) / denominator

def sparseBound (order edges : Nat) : Nat :=
  let rank := edges + 1 - order
  order + ceilDiv (3 * rank - order) 5 - rank

def forestBound (order edges : Nat) : Nat :=
  max (sparseBound order edges) <|
    max (ceilDiv (2 * order * order) (order + 2 * edges)) <|
      ceilDiv (8 * order - (2 * edges + 2)) 9

def floorRhs (order edges degree : Nat) : Nat :=
  2 * (order * (order - 1 - degree) / (2 * edges))

def ceilingRhs (order edges degree : Nat) : Nat :=
  2 * ceilDiv (order * (order - 1 - degree)) (2 * edges)

def minSumWithFrequencyCap (order cap : Nat) : Nat :=
  let groups := order / cap
  cap * groups * (groups + 1) / 2 + order % cap * (groups + 1)

def excludesLeafCount (order edges leaves : Nat) (globalMode : Bool) : Bool :=
  let rank := edges + 1 - order
  let rhs := floorRhs order edges 1
  (globalMode && decide (2 * edges < minSumWithFrequencyCap order leaves)) ||
    (decide (rhs + rank = order + 1) && decide (order < leaves + 3 * rank)) ||
    decide (rhs ≤ leaves + forestBound (order - leaves) (edges - leaves))

def excludesPair (order edges : Nat) (globalMode : Bool) : Bool :=
  let bound := forestBound order edges
  if order % 2 == 1 then
    decide (floorRhs order edges 2 ≤ bound)
  else
    decide (floorRhs order edges 3 ≤ bound) &&
      (decide (floorRhs order edges 1 ≤ bound) ||
        (List.range' 2 (order - 3)).all
          (fun leaves => excludesLeafCount order edges leaves globalMode))

def checkThrough (maximumOrder : Nat) (globalMode : Bool) : Bool :=
  (List.range' 2 (maximumOrder - 1)).all fun order =>
    (List.range' (order - 1) (order * (order - 1) / 2 + 2 - order)).all
      fun edges => excludesPair order edges globalMode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem even_floor_arithmetic : checkThrough 29 false = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem global_floor_arithmetic : checkThrough 36 true = true := by decide +kernel

/-- Read the certified Boolean for a specific order and edge count in the search range. -/
theorem checkedPair {maximumOrder order edges : Nat} {globalMode : Bool}
    (hcheck : checkThrough maximumOrder globalMode = true)
    (hn : 2 ≤ order) (hmax : order ≤ maximumOrder)
    (hm : order - 1 ≤ edges) (hupper : edges ≤ order * (order - 1) / 2) :
    excludesPair order edges globalMode = true := by
  have ho : order ∈ List.range' 2 (maximumOrder - 1) :=
    List.mem_range'_1.mpr ⟨hn, by omega⟩
  have hs : edges ∈ List.range' (order - 1) (order * (order - 1) / 2 + 2 - order) :=
    List.mem_range'_1.mpr ⟨hm, by omega⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp hcheck order ho) edges hs

def excludesCeilingLeafCount (order edges leaves : Nat) : Bool :=
  decide (edges - leaves > (order - leaves) * (order - leaves - 1) / 2) ||
    decide (ceilingRhs order edges 1 ≤ leaves + forestBound (order - leaves) (edges - leaves))

def excludesCeilingPair (order edges : Nat) : Bool :=
  let d := if order % 2 == 1 then 2 else 3
  let b := forestBound order edges
  (decide (ceilingRhs order edges d ≤ b) ||
    (decide (order = 9 ∧ edges ≤ 26) && decide (ceilingRhs order edges 2 ≤ 4) &&
      decide (ceilingRhs order edges 3 ≤ b))) &&
  ((order % 2 == 1) || decide (ceilingRhs order edges 1 ≤ b) ||
    (List.range' 2 (order - 4)).all (excludesCeilingLeafCount order edges))

def checkCeilingThrough (maximumOrder : Nat) : Bool :=
  (List.range' 2 (maximumOrder - 1)).all fun order =>
    (List.range' (order - 1) (order * (order - 1) / 2 + 2 - order)).all
      (excludesCeilingPair order)

/-- For ceiling readings, the only nonleaf pairs requiring a further graph
    lemma have order nine and at most 26 edges. The leaf cases use the core. -/
theorem ceiling_arithmetic : checkCeilingThrough 9 = true := by decide +kernel

#print axioms even_floor_arithmetic
#print axioms global_floor_arithmetic
#print axioms checkedPair
#print axioms ceiling_arithmetic

end Graffiti66
