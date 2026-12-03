import FloorMinimum
import CeilingDense

namespace Graffiti66
open SimpleGraph

private theorem ceilingRhs_anti_degree {n m d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    ceilingRhs n m d₂ ≤ ceilingRhs n m d₁ := by
  unfold ceilingRhs ceilDiv
  exact Nat.mul_le_mul_left 2 (Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left n (Nat.sub_le_sub_left h _)) _) _))

private theorem ceilingRhs_le_even_order {n m d : ℕ} (hn : Even n) (hm : n - 1 ≤ m)
    (hmpos : 0 < m) : ceilingRhs n m d ≤ n := by
  obtain ⟨k, hk⟩ := hn
  have hnum : n * (n - 1 - d) ≤ k * (2 * m) := by
    calc
      n * (n - 1 - d) ≤ n * m := Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans hm)
      _ = k * (2 * m) := by rw [hk]; ring
  have hc := ceilDiv_le_of_le_mul hnum (show 0 < 2 * m by omega)
  unfold ceilingRhs
  omega

private theorem ceiling_checkedPair {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hG : G.Connected) (horder : Fintype.card V ≤ 9) :
    excludesCeilingPair (Fintype.card V) (Nat.card G.edgeSet) = true := by
  classical
  let n := Fintype.card V
  let m := Nat.card G.edgeSet
  have hn : 2 ≤ n := Fintype.one_lt_card
  have hmo := hG.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card (α := V)] at hmo
  have hm : n - 1 ≤ m := by omega
  have hupper : m ≤ n * (n - 1) / 2 := by
    unfold m n
    rw [Nat.card_eq_fintype_card, ← G.edgeFinset_card, ← Nat.choose_two_right]
    exact G.card_edgeFinset_le_card_choose_two
  have hon : n ∈ List.range' 2 (9 - 1) := List.mem_range'_1.mpr ⟨hn, by omega⟩
  have hom : m ∈ List.range' (n - 1) (n * (n - 1) / 2 + 2 - n) :=
    List.mem_range'_1.mpr ⟨hm, by omega⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp ceiling_arithmetic n hon) m hom

/-- The ceiling lower bound follows from the integer certificate and the
    order-nine forest bound for graphs with a degree-two vertex. -/
theorem ceiling_le_of_nine_vertex_bound {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    {d f : ℕ} (hmode : WinsEvenMode G d) (horder : Fintype.card V ≤ 9)
    (hmax : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ f)
    (hDense : Fintype.card V = 9 → Nat.card G.edgeSet ≤ 26 →
      (∃ v, G.degree v = 2) → 4 ≤ f) :
    ceilingRhs (Fintype.card V) (Nat.card G.edgeSet) d ≤ f := by
  classical
  let n := Fintype.card V
  let m := Nat.card G.edgeSet
  have hn : 2 ≤ n := Fintype.one_lt_card
  have hb : forestBound n m ≤ f := forestBound_le G hG hmax
  have hcert := ceiling_checkedPair G hG horder
  change excludesCeilingPair n m = true at hcert
  by_cases hd : d = 1
  · subst d
    have hnEven : Even n := by
      obtain ⟨k, hk⟩ := hmode.2.1
      exact ⟨k + 1, by change n - 1 - 1 = k + k at hk; omega⟩
    have hnOdd : n % 2 ≠ 1 := by obtain ⟨k, hk⟩ := hnEven; omega
    simp [excludesCeilingPair, hnOdd] at hcert
    obtain hc | hCounts := hcert.2
    · exact hc.trans hb
    by_cases hA : G.IsAcyclic
    · have hmo := hG.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card (α := V)] at hmo
      have hs := hmax Finset.univ (hA.induce (Finset.univ : Finset V))
      rw [Finset.card_univ] at hs
      exact (ceilingRhs_le_even_order hnEven (m := m) (d := 1) (by omega) (by omega)).trans hs
    simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hA
    obtain ⟨z, p, hp⟩ := hA
    let l := frequency G 1
    have hl : 2 ≤ l := leaves_ge_two_of_winsEvenMode G hnEven hmode
    have hsmall := leafPeel_order_ge_three G hG p hp
    change 3 ≤ n - l at hsmall
    have htest := hCounts l hl (by omega)
    simp [excludesCeilingLeafCount] at htest
    obtain hTooMany | hPeel := htest
    · let W : Set V := {u | 2 ≤ G.degree u}
      let H := G.induce W
      obtain ⟨hnW, hmW⟩ := leafPeel_counts G hG p hp
      change Nat.card W + l = n at hnW
      change Nat.card H.edgeSet + l = m at hmW
      have hcap : Nat.card H.edgeSet ≤ Nat.card W * (Nat.card W - 1) / 2 := by
        rw [Nat.card_eq_fintype_card (α := W), Nat.card_eq_fintype_card, ← H.edgeFinset_card,
          ← Nat.choose_two_right]
        exact H.card_edgeFinset_le_card_choose_two
      have hn' : Nat.card W = n - l := by omega
      have hm' : Nat.card H.edgeSet = m - l := by omega
      rw [hn', hm'] at hcap
      exact (Nat.not_lt_of_ge hcap hTooMany).elim
    · exact hPeel.trans (forestBound_after_leafPeel G hG p hp hmax)
  · obtain ⟨v, hv⟩ := exists_vertex_of_frequency_pos G hmode.1
    have hdpos : 0 < d := hv ▸ hG.preconnected.degree_pos_of_nontrivial v
    have hdlt : d < n := hv ▸ G.degree_lt_card_verts v
    obtain ⟨k, hk⟩ := hmode.2.1
    by_cases hnOdd : n % 2 = 1
    · simp [excludesCeilingPair, hnOdd, and_assoc] at hcert
      obtain hBase | ⟨h9, h26, h4, h3⟩ := hcert
      · exact (ceilingRhs_anti_degree (show 2 ≤ d by omega)).trans (hBase.trans hb)
      · by_cases hd2 : d = 2
        · exact (hd2 ▸ h4).trans (hDense h9 h26 ⟨v, hv.trans hd2⟩)
        · exact (ceilingRhs_anti_degree (show 3 ≤ d by omega)).trans (h3.trans hb)
    · simp [excludesCeilingPair, hnOdd, and_assoc] at hcert
      obtain hBase | ⟨_, _, _, h3⟩ := hcert.1
      · exact (ceilingRhs_anti_degree (show 3 ≤ d by omega)).trans (hBase.trans hb)
      · exact (ceilingRhs_anti_degree (show 3 ≤ d by omega)).trans (h3.trans hb)

theorem connected_ceiling_holds_through9 {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) {d : ℕ}
    (hmode : WinsEvenMode G d) (horder : Fintype.card V ≤ 9) :
    ∃ F : Finset V, (G.induce (F : Set V)).IsAcyclic ∧
      ceilingRhs (Fintype.card V) (Nat.card G.edgeSet) d ≤ F.card := by
  let r := ceilingRhs (Fintype.card V) (Nat.card G.edgeSet) d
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
  have hr' : r ≤ r - 1 := by
    apply ceiling_le_of_nine_vertex_bound G hG hmode horder hmax
    rintro h9 h26 ⟨v, hv⟩
    obtain ⟨F, hF, h4⟩ := exists_induced_forest_ge_four_of_order_nine_degree_two G h9 h26 v hv
    exact h4.trans (hmax F hF)
  omega

#print axioms ceiling_le_of_nine_vertex_bound
#print axioms connected_ceiling_holds_through9

end Graffiti66
