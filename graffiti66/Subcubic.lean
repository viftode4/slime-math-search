import ShiXu
import Suppression
import CubicStructure
import SubcubicTriangle

namespace Graffiti66
open SimpleGraph
universe u

/-- A smaller connected graph pays for the reduction if the lifted forest
    gains enough vertices relative to the vertices and edges removed. -/
theorem shiXu_of_reduction {V W : Type u} [Finite V] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph W) (hG : G.Connected) (hJ : J.Connected) (gain : ℕ)
    (hcost : 8 * Nat.card V + 2 * Nat.card J.edgeSet ≤
      8 * Nat.card W + 2 * Nat.card G.edgeSet + 9 * gain)
    (lift : ∀ F : Set W, (J.induce F).IsAcyclic →
      ∃ U : Set V, (G.induce U).IsAcyclic ∧ Nat.card F + gain ≤ Nat.card U)
    (hsmall : HasShiXuForest J) : HasShiXuForest G := by
  have oneComponent {Z : Type u} {H : SimpleGraph Z} (h : H.Connected) :
      Nat.card H.ConnectedComponent = 1 := by
    letI : Nonempty Z := h.nonempty
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨h.preconnected.subsingleton_connectedComponent, inferInstance⟩
  obtain ⟨F, hF, hf⟩ := hsmall
  obtain ⟨U, hU, hu⟩ := lift F hF
  rw [oneComponent hJ] at hf
  exact ⟨U, hU, by rw [oneComponent hG]; omega⟩

/-- A forest on the suppressed graph lifts with one extra vertex. -/
theorem lift_forest_of_suppression {V : Type u} [Finite V] {G : SimpleGraph V} {v a b : V}
    (hab : ¬G.Adj a b) (hn : ∀ ⦃x⦄, G.Adj v x → x = a ∨ x = b)
    (F : Set (({v} : Set V)ᶜ : Set V))
    (hF : (((G ⊔ SimpleGraph.edge a b).induce {v}ᶜ).induce F).IsAcyclic) :
    ∃ U : Set V, (G.induce U).IsAcyclic ∧ Nat.card U = Nat.card F + 1 := by
  let S : Set V := Subtype.val '' F
  obtain ⟨hS, hcard⟩ := lift_induced_forest (G ⊔ SimpleGraph.edge a b) _ F hF
  have hv : v ∉ S := by
    rintro ⟨x, _, hx⟩
    exact x.property (Set.mem_singleton_iff.mpr hx)
  refine ⟨insert v S, acyclic_insert_of_suppressed hv hab (fun _ _ h ↦ hn h) hS, ?_⟩
  rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hv, ← Nat.card_coe_set_eq, hcard]

/-- The nonadjacent-neighbor case of Shi–Xu Claim 2.3. -/
theorem shiXu_of_degree_two_suppression {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) {v a b : V} (hd : G.degree v = 2)
    (ha : G.Adj v a) (hb : G.Adj v b) (hne : a ≠ b) (hab : ¬G.Adj a b)
    (hn : ∀ ⦃x⦄, G.Adj v x → x = a ∨ x = b)
    (ih : ∀ (W : Type u) [Finite W] (J : SimpleGraph W),
      Nat.card W < Nat.card V → HasShiXuForest J) : HasShiXuForest G := by
  let W : Set V := {v}ᶜ
  let J := (G ⊔ SimpleGraph.edge a b).induce W
  have hJ : J.Connected := connected_suppress hG ha hb hne hn
  obtain ⟨hn', hm⟩ := induce_compl_singleton_counts G v
  have he := edge_count_induce_sup_edge G (S := W) (by simpa [W] using ha.ne.symm)
    (by simpa [W] using hb.ne.symm) hne hab
  have hnV : 0 < Nat.card V := by
    letI : Nonempty V := ⟨v⟩
    exact Nat.card_pos
  have hmG : G.degree v ≤ Nat.card G.edgeSet := by
    classical
    rw [Nat.card_eq_fintype_card, ← G.edgeFinset_card]
    exact G.degree_le_card_edgeFinset v
  change Nat.card W = _ at hn'
  change Nat.card (G.induce W).edgeSet = Nat.card G.edgeSet - G.degree v at hm
  change Nat.card J.edgeSet = _ at he
  apply shiXu_of_reduction G J hG hJ 1 (by omega) _ (ih W J (by omega))
  intro F hF
  obtain ⟨U, hU, hc⟩ := lift_forest_of_suppression hab hn F hF
  exact ⟨U, hU, by omega⟩

private theorem shiXu_of_cubic_suppression {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hbridges : ∀ e ∈ G.edgeSet, ¬G.IsBridge e)
    (hd : ∀ z, G.degree z = 3) {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b)
    (hne : a ≠ b) (hab : ¬G.Adj a b)
    (ih : ∀ (W : Type u) [Finite W] (J : SimpleGraph W),
      Nat.card W < Nat.card V → HasShiXuForest J) : HasShiXuForest G := by
  classical
  obtain ⟨x, hx, hxa, hxb⟩ := exists_third_neighbor_of_degree_three G hne (hd v)
  let A : Set V := {x}ᶜ
  let H := G.induce A
  let v' : A := ⟨v, by simpa [A] using hx.ne⟩
  let a' : A := ⟨a, by simpa [A] using hxa.symm⟩
  let b' : A := ⟨b, by simpa [A] using hxb.symm⟩
  have hne' : a' ≠ b' := fun h ↦ hne (congrArg Subtype.val h)
  have hN := cubic_neighborSet_after_first_deletion G x v' a' b' ha hb hx hne' (hd v)
  have hNv ⦃y : A⦄ (hy : H.Adj v' y) : y = a' ∨ y = b' := by
    change y ∈ (G.induce {x}ᶜ).neighborSet v' at hy
    simpa [hN] using hy
  let W : Set A := {v'}ᶜ
  let J := (H ⊔ SimpleGraph.edge a' b').induce W
  have hH : H.Connected := connected_induce_compl_singleton_of_degree_le_three G hG hbridges
    x (by rw [hd]) v'
  have hJ : J.Connected := connected_suppress hH ha hb hne' hNv
  obtain ⟨hn', hm⟩ := cubic_suppression_deletion_counts G x v' a' b' hne' (hd x) hN
  have haW : a' ∈ W := by simpa [W] using (show H.Adj v' a' from ha).ne.symm
  have hbW : b' ∈ W := by simpa [W] using (show H.Adj v' b' from hb).ne.symm
  have he := edge_count_induce_sup_edge H haW hbW hne' hab
  change Nat.card W + 2 = Nat.card V at hn'
  change Nat.card (H.induce W).edgeSet + 5 = Nat.card G.edgeSet at hm
  change Nat.card J.edgeSet = _ at he
  apply shiXu_of_reduction G J hG hJ 1 (by omega) _ (ih W J (by omega))
  intro F hF
  obtain ⟨U, hU, hcard⟩ := lift_forest_of_suppression (G := H) (v := v') (a := a') (b := b')
    hab hNv F hF
  obtain ⟨hU', hcard'⟩ := lift_induced_forest G A U hU
  exact ⟨Subtype.val '' U, hU', by omega⟩

private theorem shiXu_of_triangle_neighbors {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hbridges : ∀ e ∈ G.edgeSet, ¬G.IsBridge e)
    (hMax : ∀ z, G.degree z ≤ 3) {v a b : V} (hd : G.degree v = 2)
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : G.Adj a b)
    (hn : ∀ ⦃x⦄, G.Adj v x → x = a ∨ x = b)
    (ih : ∀ (W : Type u) [Finite W] (J : SimpleGraph W),
      Nat.card W < Nat.card V → HasShiXuForest J) : HasShiXuForest G := by
  classical
  let W : Set V := ({v, a, b} : Set V)ᶜ
  have htriangle : Nat.card ({v, a, b} : Set V) = 3 := by
    rw [Nat.card_coe_set_eq]
    simp [ha.ne, hb.ne, hab.ne]
  have hnV : 3 ≤ Nat.card V := htriangle ▸
    Nat.card_le_card_of_injective (fun z : ({v, a, b} : Set V) ↦ z.val) Subtype.val_injective
  by_cases hw : W.Nonempty
  · let J := G.induce W
    obtain ⟨hJ, hv, he⟩ := subcubic_triangle_delete G hG hbridges hMax hd ha hb hab hw
    obtain ⟨d, _, _, _, hBoundary, _⟩ := triangle_boundary hG hbridges hMax hd ha hb hab hw
    change Nat.card W = _ at hv
    change Nat.card G.edgeSet = Nat.card J.edgeSet + 5 at he
    apply shiXu_of_reduction G J hG hJ 2 (by omega) _ (ih W J (by omega))
    intro F hF
    obtain ⟨hS, hs⟩ := lift_induced_forest G W F hF
    let S : Set V := Subtype.val '' F
    have hsub : S ⊆ W := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hna : a ∉ S := fun h ↦ hsub h (by simp)
    have hnb : b ∉ S := fun h ↦ hsub h (by simp)
    have hnv : v ∉ S := fun h ↦ hsub h (by simp)
    have hFa : (G.induce (insert a S)).IsAcyclic := by
      refine acyclic_insert_of_suppressed (a := d.val) (b := d.val) hna G.irrefl ?_ ?_
      · intro z hz hAdj
        rcases hBoundary a (by simp) ⟨z, hsub hz⟩ hAdj with h | h
        · exact Or.inl (congrArg Subtype.val h.2)
        · exact (hab.ne h.1).elim
      · simpa using hS
    have hFv : (G.induce (insert v (insert a S))).IsAcyclic := by
      refine acyclic_insert_of_suppressed (a := a) (b := a) (by simp [ha.ne, hnv]) G.irrefl ?_ ?_
      · intro z hz hAdj
        rcases hn hAdj with h | rfl
        · exact Or.inl h
        · exact (hnb ((Set.mem_insert_iff.mp hz).resolve_left hab.ne.symm)).elim
      · simpa using hFa
    refine ⟨_, hFv, ?_⟩
    simp only [Nat.card_coe_set_eq] at hs ⊢
    rw [Set.ncard_insert_of_notMem (by simp [ha.ne, hnv]), Set.ncard_insert_of_notMem hna, hs]
  · have hself : ({v, a, b} : Set V) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      by_contra hz
      exact hw ⟨z, hz⟩
    have horder : Nat.card V = 3 := by simpa [hself] using htriangle
    have hm : 2 ≤ Nat.card G.edgeSet := by
      rw [← hd, Nat.card_eq_fintype_card, ← G.edgeFinset_card]
      exact G.degree_le_card_edgeFinset v
    have hpair : Nat.card ({v, a} : Set V) = 2 := by rw [Nat.card_coe_set_eq]; simp [ha.ne]
    have hF : (G.induce ({v, a} : Set V)).IsAcyclic := by
      apply SimpleGraph.IsAcyclic.of_card_le_two
      rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card, hpair]
      decide
    letI : Nonempty V := hG.nonempty
    have hpos : 0 < Nat.card G.ConnectedComponent := Nat.card_pos
    exact ⟨_, hF, by omega⟩

/-- Shi–Xu Claim 2.3, retaining only the induced-forest inequality. -/
theorem shiXu_subcubic (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hbridges : ∀ e ∈ G.edgeSet, ¬G.IsBridge e)
    (hMax : ∀ z, G.degree z ≤ 3)
    (ih : ∀ (W : Type u) [Finite W] (J : SimpleGraph W),
      Nat.card W < Nat.card V → HasShiXuForest J) : HasShiXuForest G := by
  classical
  rcases subsingleton_or_nontrivial V with hs | ht
  · letI : Subsingleton V := hs
    exact shiXuForest_of_subsingleton G
  · letI : Nontrivial V := ht
    by_cases hd : ∃ v, G.degree v = 2
    · obtain ⟨v, hv⟩ := hd
      have hN : (G.neighborSet v).ncard = 2 := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree, hv]
      obtain ⟨a, b, hne, hN⟩ := Set.ncard_eq_two.mp hN
      have ha : G.Adj v a := by change a ∈ G.neighborSet v; simp [hN]
      have hb : G.Adj v b := by change b ∈ G.neighborSet v; simp [hN]
      have hn ⦃x : V⦄ (hx : G.Adj v x) : x = a ∨ x = b := by
        change x ∈ G.neighborSet v at hx
        simpa [hN] using hx
      by_cases hab : G.Adj a b
      · exact shiXu_of_triangle_neighbors G hG hbridges hMax hv ha hb hab hn ih
      · exact shiXu_of_degree_two_suppression G hG hv ha hb hne hab hn ih
    · have hCubic (v : V) : G.degree v = 3 := by
        have h₂ := two_le_degree_of_bridgeless G hG hbridges v
        have h₃ := hMax v
        have hne : G.degree v ≠ 2 := fun h ↦ hd ⟨v, h⟩
        omega
      by_cases hclique : ∀ (v : V) {a b : V}, G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b
      · exact shiXuForest_of_cubic_clique_neighborhoods G hG hCubic hclique
      · push Not at hclique
        obtain ⟨v, a, b, ha, hb, hne, hab⟩ := hclique
        exact shiXu_of_cubic_suppression G hG hbridges hCubic ha hb hne hab ih

/-- Shi–Xu's inequality for every finite simple graph, including disconnected graphs. -/
theorem shiXu_finite_graph {V : Type u} [Finite V] (G : SimpleGraph V) : HasShiXuForest G :=
  shiXu_of_subcubic_reduction shiXu_subcubic G

#print axioms shiXu_of_degree_two_suppression
#print axioms shiXu_subcubic
#print axioms shiXu_finite_graph

end Graffiti66
