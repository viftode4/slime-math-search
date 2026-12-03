import Suppression

namespace Graffiti66
open SimpleGraph

private theorem pair_acyclic {V : Type*} [Fintype V] (G : SimpleGraph V) {a b : V}
    (hne : a ≠ b) : (G.induce ({a, b} : Set V)).IsAcyclic := by
  classical
  apply SimpleGraph.IsAcyclic.of_card_le_two
  rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    Set.ncard_pair hne]
  decide

private theorem triple_acyclic_of_missing_edge {V : Type*} [Fintype V] (G : SimpleGraph V)
    {x y z : V} (hneq : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hxy : ¬G.Adj x y) :
    (G.induce ({x, y, z} : Set V)).IsAcyclic := by
  let A : Set V := {x, z}
  let B : Set V := {y, z}
  have heq : A ∪ B = {x, y, z} := by
    ext w
    simp only [A, B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← heq]
  apply isAcyclic_induce_union_of_subsingleton_inter (pair_acyclic G hxz) (pair_acyclic G hyz)
  · intro p hp q hq
    have hcommon : ∀ w ∈ A ∩ B, w = z := by
      intro w hw
      simp only [A, B, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with ⟨rfl | rfl, h | h⟩
      · exact (hneq h).elim
      · exact h
      · rfl
      · rfl
    exact (hcommon p hp).trans (hcommon q hq).symm
  · intro p q hp hq
    have hpz : p ≠ z := fun he ↦ hp.2 (by rw [he]; simp)
    have hqz : q ≠ z := fun he ↦ hq.2 (by rw [he]; simp)
    have hpx : p = x := ((Set.mem_insert_iff.mp hp.1)).resolve_right hpz
    have hqy : q = y := ((Set.mem_insert_iff.mp hq.1)).resolve_right hqz
    exact hpx ▸ hqy ▸ hxy

/-- In the order-nine ceiling exception, some missing edge among the retained
    vertices away from the pair of neighbors yields a forest of order four. -/
theorem exists_induced_forest_ge_four_of_order_nine_degree_two
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (horder : Fintype.card V = 9) (hedges : Nat.card G.edgeSet ≤ 26)
    (v : V) (hv : G.degree v = 2) :
    ∃ F : Finset V, (G.induce (F : Set V)).IsAcyclic ∧ 4 ≤ F.card := by
  classical
  have hN : (G.neighborSet v).ncard = 2 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree, hv]
  obtain ⟨a, b, hab, hN⟩ := Set.ncard_eq_two.mp hN
  have ha : G.Adj v a := by change a ∈ G.neighborSet v; simp [hN]
  have hb : G.Adj v b := by change b ∈ G.neighborSet v; simp [hN]
  have hn ⦃x : V⦄ (hx : G.Adj v x) : x = a ∨ x = b := by
    change x ∈ G.neighborSet v at hx
    simpa [hN] using hx
  let W : Set V := {v}ᶜ
  have haW : a ∈ W := by simpa [W] using ha.ne.symm
  have hbW : b ∈ W := by simpa [W] using hb.ne.symm
  obtain ⟨hW, hm⟩ := induce_compl_singleton_counts G v
  have hwcard : Fintype.card W = 8 := by
    change Nat.card W = Nat.card V - 1 at hW
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, horder] at hW
    exact hW
  have hmW : Nat.card (G.induce W).edgeSet ≤ 24 := by
    change Nat.card (G.induce W).edgeSet = Nat.card G.edgeSet - G.degree v at hm
    omega
  obtain ⟨x, hx, y, hy, hxy, hya, hyb, hmissing⟩ :
      ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ y ≠ a ∧ y ≠ b ∧ ¬G.Adj x y := by
    by_contra! h
    have htop : (G ⊔ SimpleGraph.edge a b).induce W = ⊤ := by
      ext i j
      change (G.Adj i.val j.val ∨ (SimpleGraph.edge a b).Adj i.val j.val) ↔ i ≠ j
      refine ⟨fun hadj heq ↦ hadj.elim (fun hG ↦ hG.ne (congrArg Subtype.val heq))
        (fun hE ↦ hE.ne (congrArg Subtype.val heq)), fun hne ↦ ?_⟩
      have hnV : i.val ≠ j.val := fun heq ↦ hne (Subtype.ext heq)
      by_cases hj : j.val = a ∨ j.val = b
      · by_cases hi : i.val = a ∨ i.val = b
        · right
          apply (SimpleGraph.edge_adj ..).mpr
          refine ⟨?_, hnV⟩
          rcases hi with hi | hi <;> rcases hj with hj | hj
          · exact (hnV (hi.trans hj.symm)).elim
          · exact Or.inl ⟨hi, hj⟩
          · exact Or.inr ⟨hi, hj⟩
          · exact (hnV (hi.trans hj.symm)).elim
        · obtain ⟨hia, hib⟩ := not_or.mp hi
          exact Or.inl (h _ j.property _ i.property hnV.symm hia hib).symm
      · obtain ⟨hja, hjb⟩ := not_or.mp hj
        exact Or.inl (h _ i.property _ j.property hnV hja hjb)
    have htopm : Nat.card ((⊤ : SimpleGraph W).edgeSet) = 28 := by
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hwcard]
      decide
    by_cases hAdj : G.Adj a b
    · rw [G.sup_edge_of_adj hAdj] at htop
      rw [htop, htopm] at hmW
      omega
    · have hAdd := edge_count_induce_sup_edge G haW hbW hab hAdj
      rw [htop, htopm] at hAdd
      omega
  let T : Finset V := {v, a, b, x, y}
  have hT : T.card ≤ 5 := by
    have h₁ := Finset.card_insert_le v ({a, b, x, y} : Finset V)
    have h₂ := Finset.card_insert_le a ({b, x, y} : Finset V)
    have h₃ := Finset.card_insert_le b ({x, y} : Finset V)
    have h₄ := Finset.card_insert_le x ({y} : Finset V)
    rw [Finset.card_singleton] at h₄
    dsimp [T]
    omega
  have hless : T.card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ, horder]
    omega
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hless
  have hz' : z ≠ v ∧ z ≠ a ∧ z ≠ b ∧ z ≠ x ∧ z ≠ y := by simpa [T] using hz
  let F : Finset V := {v, x, y, z}
  have hxv : x ≠ v := by simpa [W] using hx
  have hyv : y ≠ v := by simpa [W] using hy
  have hfcard : F.card = 4 := by
    simp [F, hxv.symm, hyv.symm, hz'.1.symm, hxy, hz'.2.2.2.1.symm, hz'.2.2.2.2.symm]
  have hTriple : (G.induce ({x, y, z} : Set V)).IsAcyclic :=
    triple_acyclic_of_missing_edge G hxy hz'.2.2.2.1.symm hz'.2.2.2.2.symm hmissing
  have hRest : ∀ w ∈ ({x, y, z} : Set V), G.Adj v w → w = x := by
    intro w hw hadj
    have hAb := hn hadj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · rfl
    · exact (hAb.elim hya hyb).elim
    · exact (hAb.elim hz'.2.1 hz'.2.2.1).elim
  have hForest : (G.induce (insert v ({x, y, z} : Set V))).IsAcyclic := by
    refine acyclic_insert_of_suppressed (a := x) (b := x) (by simp [hxv.symm, hyv.symm, hz'.1.symm])
      G.irrefl (fun _ hw hwadj ↦ Or.inl (hRest _ hw hwadj)) ?_
    simpa using hTriple
  have hcoe : (F : Set V) = insert v ({x, y, z} : Set V) := by ext w; simp [F]
  exact ⟨F, by rw [hcoe]; exact hForest, by omega⟩

#print axioms exists_induced_forest_ge_four_of_order_nine_degree_two

end Graffiti66
