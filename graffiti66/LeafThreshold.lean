import LeafCounts
import ThresholdBridge

namespace Graffiti66

universe u

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every cycle supplies at least three vertices to the core of original nonleaves. -/
theorem nonleaf_core_card_ge_three {a : V} (p : G.Walk a a) (hp : p.IsCycle) :
    3 ≤ Nat.card {v : V | 2 ≤ G.degree v} := by
  classical
  let S : Set V := {v | 2 ≤ G.degree v}
  have hInside (v : V) (hv : v ∈ p.support) : v ∈ S := by
    have hc := hp.ncard_neighborSet_toSubgraph_eq_two hv
    have hle := Set.ncard_le_ncard (p.toSubgraph.neighborSet_subset v)
    rw [hc, Set.ncard_eq_toFinset_card'] at hle
    change 2 ≤ G.degree v
    rw [← G.card_neighborSet_eq_degree v, ← Set.toFinset_card]
    convert hle
  have hsub : p.support.tail.toFinset ⊆ S.toFinset := by
    intro x hx
    apply Set.mem_toFinset.mpr
    exact hInside x (List.mem_of_mem_tail (List.mem_toFinset.mp hx))
  have hLength : p.support.tail.length = p.length := by
    rw [List.length_tail, p.length_support]
    omega
  have hCard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hp.support_nodup, hLength,
    Set.toFinset_card, ← Nat.card_eq_fintype_card] at hCard
  exact hp.three_le_length.trans hCard

/-- A connected graph with a cycle retains at least three vertices after removing
    all vertices that were leaves in the original graph. -/
theorem leafPeel_order_ge_three (h : G.Connected) {a : V} (p : G.Walk a a)
    (hp : p.IsCycle) : 3 ≤ Fintype.card V - frequency G 1 := by
  have hc := nonleaf_core_card_ge_three G p hp
  have hn := (leafPeel_counts G h p hp).1
  omega

/-- Lifting forests from the leaf core adds every original leaf to their order. -/
theorem forestBound_after_leafPeel
    (h : G.Connected) {a : V} (p : G.Walk a a) (hp : p.IsCycle) {f : ℕ}
    (hmax : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ f) :
    frequency G 1 +
      forestBound (Fintype.card V - frequency G 1) (Nat.card G.edgeSet - frequency G 1) ≤ f := by
  classical
  let S : Set V := {v | 2 ≤ G.degree v}
  let H := G.induce S
  let L : Set V := {v | G.degree v = 1}
  have hLeaves : Nat.card L = frequency G 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  have hConn : H.Connected := connected_induce_nonleaves_of_cycle G h p hp
  have hCore : 3 ≤ Nat.card S := nonleaf_core_card_ge_three G p hp
  letI : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hLift (F : Finset S) (hF : (H.induce (F : Set S)).IsAcyclic) :
      F.card + frequency G 1 ≤ f := by
    let A : Set V := Subtype.val '' (F : Set S)
    obtain ⟨hA, hACard⟩ := lift_induced_forest G S (F : Set S) hF
    have hDisj : Disjoint A L := by
      refine Set.disjoint_left.mpr ?_
      rintro x ⟨s, _, rfl⟩ hx
      have hs := s.property
      change 2 ≤ G.degree s.val at hs
      change G.degree s.val = 1 at hx
      omega
    have hForest : (G.induce (A ∪ L)).IsAcyclic :=
      induce_union_isAcyclic_of_degree_le_one G A L hA (by
        intro x hx
        change G.degree x = 1 at hx
        omega)
    let Q := (A ∪ L).toFinset
    have hQ : (Q : Set V) = A ∪ L := Set.coe_toFinset _
    have hBound := hmax Q (hQ.symm ▸ hForest)
    have hQCard : Q.card = Nat.card (A ∪ L : Set V) := by
      rw [← hQ, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hUnionCard : Nat.card (A ∪ L : Set V) = Nat.card A + Nat.card L :=
      Set.ncard_union_eq hDisj
    have hFCard : Nat.card (F : Set S) = F.card := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    change Nat.card A = Nat.card (F : Set S) at hACard
    omega
  have hEmpty : (H.induce ((∅ : Finset S) : Set S)).IsAcyclic := by
    apply SimpleGraph.isAcyclic_bot.anti
    intro x _ _
    have hx := x.property
    simp at hx
  have hLf : frequency G 1 ≤ f := by simpa using hLift ∅ hEmpty
  have hCoreMax (F : Finset S) (hF : (H.induce (F : Set S)).IsAcyclic) :
      F.card ≤ f - frequency G 1 := by
    have := hLift F hF
    omega
  have hBound := forestBound_le H hConn hCoreMax
  have hCounts := leafPeel_counts G h p hp
  have hN : Fintype.card S = Fintype.card V - frequency G 1 := by
    rw [← Nat.card_eq_fintype_card]
    have hn := hCounts.1
    change Nat.card S + frequency G 1 = Fintype.card V at hn
    omega
  have hM : Nat.card H.edgeSet = Nat.card G.edgeSet - frequency G 1 := by
    have hm := hCounts.2
    change Nat.card H.edgeSet + frequency G 1 = Nat.card G.edgeSet at hm
    omega
  rw [hN, hM] at hBound
  omega

#print axioms nonleaf_core_card_ge_three
#print axioms leafPeel_order_ge_three
#print axioms forestBound_after_leafPeel

end Graffiti66
