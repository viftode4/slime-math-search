import DegreeModes
import ThresholdBridge
import FrequencyCap
import LeafThreshold

namespace Graffiti66
open SimpleGraph

private theorem floorRhs_anti_degree {n m d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    floorRhs n m d₂ ≤ floorRhs n m d₁ := by
  unfold floorRhs
  exact Nat.mul_le_mul_left 2 (Nat.div_le_div_right
    (Nat.mul_le_mul_left n (Nat.sub_le_sub_left h _)))

private theorem floorRhs_le_order {n m d : ℕ} (hm : n - 1 ≤ m) (hmpos : 0 < m) :
    floorRhs n m d ≤ n := by
  unfold floorRhs
  have hdiv := Nat.div_mul_le_self (n * (n - 1 - d)) (2 * m)
  have hprod := Nat.mul_le_mul_left n ((Nat.sub_le (n - 1) d).trans hm)
  apply Nat.le_of_mul_le_mul_right (c := m) _ hmpos
  calc
    (2 * (n * (n - 1 - d) / (2 * m))) * m = (n * (n - 1 - d) / (2 * m)) * (2 * m) := by ac_rfl
    _ ≤ n * m := hdiv.trans hprod

theorem exists_vertex_of_frequency_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 0 < frequency G d) : ∃ v, G.degree v = d := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hd
  exact ⟨v, (Finset.mem_filter.mp hv).2⟩

/-- The arithmetic certificate excludes every eligible nonleaf degree. -/
theorem floor_nonleaf_le_of_checkedPair {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) {d f : ℕ} {globalMode : Bool}
    (hmode : WinsEvenMode G d) (hd : d ≠ 1)
    (hcert : excludesPair (Fintype.card V) (Nat.card G.edgeSet) globalMode = true)
    (hmax : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ f) :
    floorRhs (Fintype.card V) (Nat.card G.edgeSet) d ≤ f := by
  let n := Fintype.card V
  let m := Nat.card G.edgeSet
  obtain ⟨v, hv⟩ := exists_vertex_of_frequency_pos G hmode.1
  have hdpos : 0 < d := hv ▸ hG.preconnected.degree_pos_of_nontrivial v
  have hdlt : d < n := hv ▸ G.degree_lt_card_verts v
  obtain ⟨k, hk⟩ := hmode.2.1
  have hb : forestBound n m ≤ f := forestBound_le G hG hmax
  change excludesPair n m globalMode = true at hcert
  by_cases hn : n % 2 = 1
  · have hcalc : floorRhs n m 2 ≤ forestBound n m := by simpa [excludesPair, hn] using hcert
    exact (floorRhs_anti_degree (show 2 ≤ d by omega)).trans (hcalc.trans hb)
  · have hcalc : floorRhs n m 3 ≤ forestBound n m := by
      simp [excludesPair, hn] at hcert
      exact hcert.1
    exact (floorRhs_anti_degree (show 3 ≤ d by omega)).trans (hcalc.trans hb)

/-- For an acyclic connected graph, the entire vertex set beats the floor bound. -/
theorem floor_le_of_acyclic {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hG : G.Connected) (hF : G.IsAcyclic) {d f : ℕ}
    (hmax : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ f) :
    floorRhs (Fintype.card V) (Nat.card G.edgeSet) d ≤ f := by
  have hm := hG.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card (α := V)] at hm
  have hn : 1 < Fintype.card V := Fintype.one_lt_card
  have hu := hmax Finset.univ (hF.induce (Finset.univ : Finset V))
  rw [Finset.card_univ] at hu
  exact (floorRhs_le_order (by omega) (by omega)).trans hu

/-- Soundness of the arithmetic certificate for a graph whose mode is leaves. -/
theorem floor_leaf_le_of_checkedPair {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) {f : ℕ} {globalMode : Bool}
    (hmode : WinsEvenMode G 1)
    (hcap : globalMode = true → ∀ k, frequency G k ≤ frequency G 1)
    (hcert : excludesPair (Fintype.card V) (Nat.card G.edgeSet) globalMode = true)
    (hmax : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ f) :
    floorRhs (Fintype.card V) (Nat.card G.edgeSet) 1 ≤ f := by
  classical
  by_cases hA : G.IsAcyclic
  · exact floor_le_of_acyclic G hG hA hmax
  let n := Fintype.card V
  let m := Nat.card G.edgeSet
  let l := frequency G 1
  have hn : 2 ≤ n := Fintype.one_lt_card
  have hnEven : Even n := by
    obtain ⟨k, hk⟩ := hmode.2.1
    exact ⟨k + 1, by change n - 1 - 1 = k + k at hk; omega⟩
  have hnOdd : n % 2 ≠ 1 := by obtain ⟨k, hk⟩ := hnEven; omega
  change excludesPair n m globalMode = true at hcert
  simp [excludesPair, hnOdd] at hcert
  obtain hBound | hCounts := hcert.2
  · exact hBound.trans (forestBound_le G hG hmax)
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hA
  obtain ⟨z, p, hp⟩ := hA
  have hLc : 2 ≤ l := leaves_ge_two_of_winsEvenMode G hnEven hmode
  have hsmall := leafPeel_order_ge_three G hG p hp
  change 3 ≤ n - l at hsmall
  have hcForL := hCounts l hLc (by omega)
  simp [excludesLeafCount, or_assoc] at hcForL
  obtain ⟨hg, hdegree⟩ | ⟨hrhs, hrank⟩ | hPeel := hcForL
  · have hm := minSumWithFrequencyCap_le_twice_edges G hG l (hcap hg)
    exact (Nat.not_lt_of_ge hm hdegree).elim
  · by_contra! hbad
    change f < floorRhs n m 1 at hbad
    have hRank := cycleSpace_finrank_of_connected G hG
    have hMaxRank (F : Finset V) (hF : (G.induce (F : Set V)).IsAcyclic) :
        F.card + Module.finrank (ZMod 2) (cycleSpace G) ≤ n := by
      have h := hmax F hF
      rw [hRank]
      change F.card + (m + 1 - n) ≤ n
      omega
    have hNonleaves := nonleaves_ge_three_cycleRank_of_equality G hMaxRank
    rw [hRank] at hNonleaves
    have hsize := (leafPeel_counts G hG p hp).1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hsize
    change (Finset.univ.filter fun v ↦ 2 ≤ G.degree v).card + l = n at hsize
    change 3 * (m + 1 - n) ≤ (Finset.univ.filter fun v ↦ 2 ≤ G.degree v).card at hNonleaves
    omega
  · exact hPeel.trans (forestBound_after_leafPeel G hG p hp hmax)

/-- Any order range certified by `checkThrough` has no connected counterexample. -/
theorem connected_floor_of_checkThrough {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) {d N : ℕ} {globalMode : Bool}
    (hmode : WinsEvenMode G d)
    (hcap : globalMode = true → ∀ k, frequency G k ≤ frequency G d)
    (hN : Fintype.card V ≤ N) (hcheck : checkThrough N globalMode = true) :
    ∃ F : Finset V, (G.induce (F : Set V)).IsAcyclic ∧
      floorRhs (Fintype.card V) (Nat.card G.edgeSet) d ≤ F.card := by
  let r := floorRhs (Fintype.card V) (Nat.card G.edgeSet) d
  by_cases hr : r = 0
  · refine ⟨∅, ?_, ?_⟩
    · rw [Finset.coe_empty]
      exact SimpleGraph.IsAcyclic.of_subsingleton
    · change r ≤ (∅ : Finset V).card
      rw [hr, Finset.card_empty]
  by_contra! h
  have hmax (F : Finset V) (hF : (G.induce (F : Set V)).IsAcyclic) : F.card ≤ r - 1 := by
    have hlt : F.card < r := h F hF
    omega
  have hcert := checkedPair_of_connected G hG hcheck Fintype.one_lt_card hN
  have hle : r ≤ r - 1 := by
    by_cases hd : d = 1
    · subst d
      exact floor_leaf_le_of_checkedPair G hG hmode hcap hcert hmax
    · exact floor_nonleaf_le_of_checkedPair G hG hmode hd hcert hmax
  omega

theorem connected_even_floor_holds_through29 {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) {d : ℕ}
    (hmode : WinsEvenMode G d) (hN : Fintype.card V ≤ 29) :
    ∃ F : Finset V, (G.induce (F : Set V)).IsAcyclic ∧
      floorRhs (Fintype.card V) (Nat.card G.edgeSet) d ≤ F.card :=
  connected_floor_of_checkThrough G hG hmode (fun h ↦ False.elim (Bool.noConfusion h)) hN
    even_floor_arithmetic

theorem connected_global_floor_holds_through36 {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) {d : ℕ}
    (hmode : WinsEvenMode G d) (hcap : ∀ k, frequency G k ≤ frequency G d)
    (hN : Fintype.card V ≤ 36) :
    ∃ F : Finset V, (G.induce (F : Set V)).IsAcyclic ∧
      floorRhs (Fintype.card V) (Nat.card G.edgeSet) d ≤ F.card :=
  connected_floor_of_checkThrough G hG hmode (fun _ ↦ hcap) hN global_floor_arithmetic

#print axioms floor_nonleaf_le_of_checkedPair
#print axioms floor_le_of_acyclic
#print axioms connected_even_floor_holds_through29
#print axioms connected_global_floor_holds_through36

end Graffiti66
