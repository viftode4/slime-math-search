import DegreeModes
import Thresholds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

namespace Graffiti66

open scoped BigOperators

/-- Count the entries at or below a cutoff by their positive values. -/
private theorem count_at_most_of_frequency_cap {V : Type*} (s : Finset V) (degree : V → ℕ)
    (cap : ℕ) (positive : ∀ v ∈ s, 0 < degree v)
    (frequency : ∀ d, (s.filter (fun v ↦ degree v = d)).card ≤ cap) (cutoff : ℕ) :
    (s.filter (fun v ↦ degree v ≤ cutoff)).card ≤ cap * cutoff := by
  classical
  have count := Finset.sum_card_fiberwise_eq_card_filter s (Finset.Icc 1 cutoff) degree
  have hfilter : s.filter (fun v ↦ degree v ∈ Finset.Icc 1 cutoff) =
      s.filter (fun v ↦ degree v ≤ cutoff) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, positive v h.1, h.2⟩⟩
  rw [hfilter] at count
  rw [← count]
  calc
    _ ≤ ∑ _ ∈ Finset.Icc 1 cutoff, cap := Finset.sum_le_sum (fun d _ ↦ frequency d)
    _ = cap * cutoff := by simp [Nat.card_Icc, Nat.mul_comm]

/-- At each cutoff, count one unit of the deficit of each value below the
target. Double counting then gives the sharp capped-frequency sum bound. -/
theorem minSumWithFrequencyCap_le_sum {V : Type*} (s : Finset V) (degree : V → ℕ)
    (cap : ℕ) (positive : ∀ v ∈ s, 0 < degree v)
    (frequency : ∀ d, (s.filter (fun v ↦ degree v = d)).card ≤ cap) :
    minSumWithFrequencyCap s.card cap ≤ ∑ v ∈ s, degree v := by
  classical
  let groups := s.card / cap
  let remainder := s.card % cap
  let triangle := ∑ k ∈ Finset.range (groups + 1), k
  let cutoffs := Finset.range (groups + 1)
  have deficit (v : V) :
      groups + 1 ≤ degree v + (cutoffs.filter (fun k ↦ degree v ≤ k)).card := by
    have hfilter : cutoffs.filter (fun k ↦ degree v ≤ k) = Finset.Ico (degree v) (groups + 1) := by
      ext k
      simp [cutoffs, and_comm]
    rw [hfilter, Nat.card_Ico]
    omega
  have doubleCount :
      (∑ v ∈ s, (cutoffs.filter (fun k ↦ degree v ≤ k)).card) =
        ∑ k ∈ cutoffs, (s.filter (fun v ↦ degree v ≤ k)).card := by
    calc
      _ = ∑ v ∈ s, ∑ k ∈ cutoffs, if degree v ≤ k then 1 else 0 := by
        exact Finset.sum_congr rfl (fun v _ ↦ Finset.natCast_card_filter (R := ℕ) _ _)
      _ = ∑ k ∈ cutoffs, ∑ v ∈ s, if degree v ≤ k then 1 else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun k _ ↦ Finset.sum_boole (R := ℕ) _ _)
  have hsum : s.card * (groups + 1) ≤ (∑ v ∈ s, degree v) + cap * triangle := by
    calc
      _ = ∑ _ ∈ s, (groups + 1) := (Finset.sum_const_nat (fun _ _ ↦ rfl)).symm
      _ ≤ ∑ v ∈ s, (degree v + (cutoffs.filter (fun k ↦ degree v ≤ k)).card) :=
        Finset.sum_le_sum (fun v _ ↦ deficit v)
      _ = (∑ v ∈ s, degree v) + ∑ k ∈ cutoffs, (s.filter (fun v ↦ degree v ≤ k)).card := by
        rw [Finset.sum_add_distrib, doubleCount]
      _ ≤ (∑ v ∈ s, degree v) + cap * triangle := by
        apply Nat.add_le_add_left
        change _ ≤ cap * ∑ k ∈ cutoffs, k
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun k _ ↦ count_at_most_of_frequency_cap s degree cap positive frequency k)
  have triangleTwice : triangle * 2 = groups * (groups + 1) := by
    dsimp [triangle]
    rw [Finset.sum_range_id_mul_two]
    simp [Nat.mul_comm]
  have hsize : cap * groups + remainder = s.card := by
    simpa [groups, remainder, Nat.add_comm] using Nat.mod_add_div s.card cap
  have hmin : minSumWithFrequencyCap s.card cap = cap * triangle + remainder * (groups + 1) := by
    change cap * groups * (groups + 1) / 2 + remainder * (groups + 1) = _
    rw [mul_assoc, ← triangleTwice]
    simp [← mul_assoc]
  have hbalance : minSumWithFrequencyCap s.card cap + cap * triangle = s.card * (groups + 1) := by
    rw [hmin]
    calc
      cap * triangle + remainder * (groups + 1) + cap * triangle
          = cap * (triangle * 2) + remainder * (groups + 1) := by ring
      _ = (cap * groups + remainder) * (groups + 1) := by rw [triangleTwice]; ring
      _ = _ := by rw [hsize]
  omega

/-- A positive-valued function on a finite type satisfies the same bound. -/
theorem minSumWithFrequencyCap_le_sum_univ {V : Type*} [Fintype V] (degree : V → ℕ)
    (cap : ℕ) (positive : ∀ v, 0 < degree v)
    (frequency : ∀ d, ((Finset.univ : Finset V).filter (fun v ↦ degree v = d)).card ≤ cap) :
    minSumWithFrequencyCap (Fintype.card V) cap ≤ ∑ v : V, degree v := by
  simpa only [Finset.card_univ] using
    minSumWithFrequencyCap_le_sum Finset.univ degree cap (fun v _ ↦ positive v) frequency

/-- The frequency cap constrains the edge count of a nontrivial connected graph. -/
theorem minSumWithFrequencyCap_le_twice_edges {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (cap : ℕ)
    (frequencyUpperBound : ∀ d, frequency G d ≤ cap) :
    minSumWithFrequencyCap (Fintype.card V) cap ≤ 2 * Nat.card G.edgeSet := by
  have hsum := minSumWithFrequencyCap_le_sum_univ (fun v : V ↦ G.degree v) cap
    (fun v ↦ hG.preconnected.degree_pos_of_nontrivial v) frequencyUpperBound
  rw [G.sum_degrees_eq_twice_card_edges, G.edgeFinset_card,
    ← Nat.card_eq_fintype_card (α := G.edgeSet)] at hsum
  exact hsum

#print axioms minSumWithFrequencyCap_le_sum
#print axioms minSumWithFrequencyCap_le_sum_univ
#print axioms minSumWithFrequencyCap_le_twice_edges

end Graffiti66
