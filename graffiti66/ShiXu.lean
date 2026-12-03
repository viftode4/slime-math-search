import DegreeFourSides
import ForestGluing
import CutVertexForest

namespace Graffiti66

universe u

/-- Shi–Xu's forest-size inequality, with the connected-component term
    so that the inequality is additive over components. -/
def HasShiXuForest {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, (G.induce S).IsAcyclic ∧
    8 * Nat.card V ≤ 9 * Nat.card S + 2 * Nat.card G.edgeSet + 2 * Nat.card G.ConnectedComponent

open scoped BigOperators in
/-- Component witnesses can be combined with no loss in the inequality. -/
theorem shiXu_of_components {V : Type u} [Finite V] (G : SimpleGraph V)
    (h : ∀ c : G.ConnectedComponent, ∃ S : Set c.supp,
      (c.toSimpleGraph.induce S).IsAcyclic ∧
      8 * Nat.card c.supp ≤ 9 * Nat.card S + 2 * Nat.card c.toSimpleGraph.edgeSet + 2) :
    HasShiXuForest G := by
  classical
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  choose F ha hsize using h
  obtain ⟨S, hS, hcard⟩ := glue_component_forests G F ha
  have sumBound := Finset.sum_le_sum (s := (Finset.univ : Finset G.ConnectedComponent))
    (fun c _ ↦ hsize c)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, component_vertex_count,
    component_edge_count, ← hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sumBound
  rw [← Nat.card_eq_fintype_card (α := G.ConnectedComponent)] at sumBound
  exact ⟨S, hS, by simpa [Nat.mul_comm] using sumBound⟩

private theorem component_order_lt_of_not_preconnected {V : Type u} [Finite V] {G : SimpleGraph V}
    (h : ¬ G.Preconnected) (c : G.ConnectedComponent) : Nat.card c.supp < Nat.card V := by
  rw [Nat.card_coe_set_eq]
  apply Set.ncard_lt_card
  intro heq
  apply h
  intro u v
  apply c.reachable_of_mem_supp
  · rw [heq]; trivial
  · rw [heq]; trivial

/-- The order induction closes for graphs with more than one component. -/
theorem shiXu_of_smaller_components {V : Type u} [Finite V] (G : SimpleGraph V)
    (h : ¬G.Preconnected)
    (ih : ∀ (W : Type u) [Finite W] (J : SimpleGraph W),
      Nat.card W < Nat.card V → HasShiXuForest J) : HasShiXuForest G := by
  apply shiXu_of_components G
  intro c
  obtain ⟨S, hS, hb⟩ := ih c.supp c.toSimpleGraph (component_order_lt_of_not_preconnected h c)
  have hc := c.connected_toSimpleGraph
  letI : Nonempty c.supp := hc.nonempty
  have hcount : Nat.card c.toSimpleGraph.ConnectedComponent = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨hc.preconnected.subsingleton_connectedComponent, inferInstance⟩
  rw [hcount] at hb
  exact ⟨S, hS, by omega⟩

private theorem bridge_component_count {V : Type u} {G : SimpleGraph V} (h : G.Connected)
    {u v : V} (ha : G.Adj u v) (hb : G.IsBridge s(u, v)) :
    Nat.card (G.deleteEdges {s(u, v)}).ConnectedComponent = 2 := by
  classical
  let H := G.deleteEdges {s(u, v)}
  let f (b : Bool) : H.ConnectedComponent := if b then H.connectedComponentMk u else H.connectedComponentMk v
  have hne : H.connectedComponentMk u ≠ H.connectedComponentMk v :=
    fun e ↦ hb (SimpleGraph.ConnectedComponent.exact e)
  have hinj : Function.Injective f := by
    intro x y he
    cases x <;> cases y <;> simp_all [f]
    exact hne he.symm
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨w, rfl⟩ := c.exists_rep
    obtain ⟨p, hp⟩ := h.exists_isPath w u
    by_cases hmem : s(u, v) ∈ p.edges
    · have hvs := p.snd_mem_support_of_mem_edges hmem
      let q := p.takeUntil v hvs
      have havoid : s(u, v) ∉ q.edges := fun he ↦
        (SimpleGraph.Walk.endpoint_notMem_support_takeUntil hp hvs ha.ne)
          (q.fst_mem_support_of_mem_edges he)
      have hr : H.Reachable w v :=
        SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨q, havoid⟩
      exact ⟨false, (SimpleGraph.ConnectedComponent.sound hr).symm⟩
    · have hr : H.Reachable w u :=
        SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨p, hmem⟩
      exact ⟨true, (SimpleGraph.ConnectedComponent.sound hr).symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)]
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

private theorem delete_edge_card_add_one {V : Type u} [Finite V] (G : SimpleGraph V)
    (e : Sym2 V) (he : e ∈ G.edgeSet) :
    Nat.card (G.deleteEdges {e}).edgeSet + 1 = Nat.card G.edgeSet := by
  classical
  letI : Fintype V := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    ← SimpleGraph.edgeFinset_card]
  have hd : (G.deleteEdges ({e} : Set (Sym2 V))).edgeFinset = G.edgeFinset.erase e := by
    ext x
    simp [SimpleGraph.edgeSet_deleteEdges, and_comm]
  rw [hd]
  exact Finset.card_erase_add_one (SimpleGraph.mem_edgeFinset.mpr he)

/-- In the order induction, an actual bridge can be deleted and the forests
    in the two smaller components can be glued across it. -/
theorem shiXu_of_bridge {V : Type u} [Finite V] (G : SimpleGraph V)
    (h : G.Connected) {u v : V} (ha : G.Adj u v) (hb : G.IsBridge s(u, v))
    (ih : ∀ (W : Type u) [Finite W] (J : SimpleGraph W),
      Nat.card W < Nat.card V → HasShiXuForest J) : HasShiXuForest G := by
  let E : Set (Sym2 V) := {s(u, v)}
  let H := G.deleteEdges E
  have hn : ¬H.Preconnected := fun hp ↦ hb (hp u v)
  obtain ⟨S, hS, hbound⟩ := shiXu_of_smaller_components H hn ih
  have hcc : Nat.card H.ConnectedComponent = 2 := bridge_component_count h ha hb
  have hm : Nat.card H.edgeSet + 1 = Nat.card G.edgeSet := delete_edge_card_add_one G _ ha
  letI : Nonempty V := h.nonempty
  have hC : Nat.card G.ConnectedComponent = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨h.preconnected.subsingleton_connectedComponent, inferInstance⟩
  have hE : ∀ e ∈ E, G.IsBridge e := by
    intro e he
    rw [Set.mem_singleton_iff.mp he]
    exact hb
  refine ⟨S, (induce_isAcyclic_delete_bridges_iff G S E hE).mp hS, ?_⟩
  omega

/-- The deletion pays for its vertex when its degree exceeds the number
    of remaining components by at least three. -/
theorem shiXu_of_vertex_deletion {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.Connected) (v : V)
    (hd : Nat.card (G.induce {v}ᶜ).ConnectedComponent + 3 ≤ G.degree v)
    (ih : ∀ (W : Type u) [Finite W] (J : SimpleGraph W),
      Nat.card W < Nat.card V → HasShiXuForest J) : HasShiXuForest G := by
  classical
  let A : Set V := ({v} : Set V)ᶜ
  let H := G.induce A
  letI : Nonempty V := h.nonempty
  have hn : 0 < Nat.card V := Nat.card_pos
  obtain ⟨hv, he⟩ := induce_compl_singleton_counts G v
  change Nat.card A = _ at hv
  have hv' : Nat.card A < Nat.card V := by omega
  obtain ⟨S, hS, hbound⟩ := ih A H hv'
  obtain ⟨hF, hcard⟩ := lift_induced_forest G A S hS
  have hm : G.degree v ≤ Nat.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card, ← G.edgeFinset_card]
    exact G.degree_le_card_edgeFinset v
  have hnum : Nat.card G.ConnectedComponent = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨h.preconnected.subsingleton_connectedComponent, inferInstance⟩
  change Nat.card H.edgeSet = _ at he
  change Nat.card H.ConnectedComponent + 3 ≤ _ at hd
  refine ⟨Subtype.val '' S, hF, ?_⟩
  rw [hcard, hnum]
  omega

/-- A vertex of degree at least five pays for its deletion in a connected
    graph without bridges because each remaining component has two neighbors. -/
theorem shiXu_of_high_degree {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.Connected) (hbridges : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (v : V)
    (hd : 5 ≤ G.degree v)
    (ih : ∀ (W : Type u) [Finite W] (J : SimpleGraph W),
      Nat.card W < Nat.card V → HasShiXuForest J) : HasShiXuForest G := by
  apply shiXu_of_vertex_deletion G h v _ ih
  have hk := two_mul_card_components_induce_compl_singleton_le_degree G h hbridges v
  omega

/-- In the degree-four cut case either the two forests avoiding the cut
    vertex suffice, or each side gains a vertex when the cut vertex is
    restored. The restored forests may share that one vertex. -/
theorem shiXu_degree_four_cut_arithmetic (n₁ n₂ m₁ m₂ f₁ f₂ g₁ g₂ : ℕ)
    (hf₁ : 8 * n₁ ≤ 9 * f₁ + 2 * m₁ + 2)
    (hf₂ : 8 * n₂ ≤ 9 * f₂ + 2 * m₂ + 2)
    (hg₁ : 8 * (n₁ + 1) ≤ 9 * g₁ + 2 * (m₁ + 2) + 2)
    (hg₂ : 8 * (n₂ + 1) ≤ 9 * g₂ + 2 * (m₂ + 2) + 2) :
    8 * (n₁ + n₂ + 1) ≤ 9 * (f₁ + f₂) + 2 * (m₁ + m₂ + 4) + 2 ∨
    8 * (n₁ + n₂ + 1) ≤ 9 * (g₁ + g₂ - 1) + 2 * (m₁ + m₂ + 4) + 2 := by
  by_cases h : 8 * (n₁ + n₂ + 1) ≤ 9 * (f₁ + f₂) + 2 * (m₁ + m₂ + 4) + 2
  · exact Or.inl h
  · have h₁ : f₁ + 1 ≤ g₁ := by omega
    have h₂ : f₂ + 1 ≤ g₂ := by omega
    exact Or.inr (by omega)

/-- Glue the four smaller connected-graph witnesses used in the cut case.
    The sets A and B omit the cut vertex; A' and B' restore it. -/
theorem shiXu_of_two_sides {V : Type u} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) {v : V} {A B A' B' : Set V}
    (hA : A ⊆ A') (hB : B ⊆ B')
    (hInter : A' ∩ B' ⊆ {v})
    (hSep : ∀ ⦃x y⦄, x ∈ A' → y ∈ B' → x ≠ v → y ≠ v → ¬G.Adj x y)
    (hvA : v ∉ A) (hvB : v ∉ B)
    (hn : Nat.card V = Nat.card A + Nat.card B + 1)
    (hm : Nat.card G.edgeSet = Nat.card (G.induce A).edgeSet + Nat.card (G.induce B).edgeSet + 4)
    (hnA : Nat.card A' = Nat.card A + 1) (hnB : Nat.card B' = Nat.card B + 1)
    (hmA : Nat.card (G.induce A').edgeSet = Nat.card (G.induce A).edgeSet + 2)
    (hmB : Nat.card (G.induce B').edgeSet = Nat.card (G.induce B).edgeSet + 2)
    (hcA : (G.induce A).Connected) (hcB : (G.induce B).Connected)
    (hcA' : (G.induce A').Connected) (hcB' : (G.induce B').Connected)
    (ih : ∀ (W : Type u) [Finite W] (J : SimpleGraph W),
      Nat.card W < Nat.card V → HasShiXuForest J) : HasShiXuForest G := by
  classical
  have ccOne {W : Type u} {J : SimpleGraph W} (h : J.Connected) :
      Nat.card J.ConnectedComponent = 1 := by
    letI : Nonempty W := h.nonempty
    exact Nat.card_eq_one_iff_unique.mpr ⟨h.preconnected.subsingleton_connectedComponent, inferInstance⟩
  have onSide (U : Set V) (hc : (G.induce U).Connected) (hlt : Nat.card U < Nat.card V) :
      ∃ S : Set V, S ⊆ U ∧ (G.induce S).IsAcyclic ∧
        8 * Nat.card U ≤ 9 * Nat.card S + 2 * Nat.card (G.induce U).edgeSet + 2 := by
    obtain ⟨S, hF, hs⟩ := ih U (G.induce U) hlt
    obtain ⟨hF', hcard⟩ := lift_induced_forest G U S hF
    rw [ccOne hc] at hs
    refine ⟨Subtype.val '' S, ?_, hF', ?_⟩
    · rintro _ ⟨x, _, rfl⟩
      exact x.property
    · omega
  have glue {S T : Set V} (hs : S ⊆ A') (ht : T ⊆ B')
      (hFS : (G.induce S).IsAcyclic) (hFT : (G.induce T).IsAcyclic)
      (hsV : v ∈ S ↔ v ∈ T) :
      (G.induce (S ∪ T)).IsAcyclic := by
    have hinter : S ∩ T ⊆ {v} := fun _ hx ↦ hInter ⟨hs hx.1, ht hx.2⟩
    apply isAcyclic_induce_union_of_subsingleton_inter hFS hFT (Set.subsingleton_singleton.anti hinter)
    intro x y hx hy
    refine hSep (hs hx.1) (ht hy.1) ?_ ?_
    · rintro rfl
      exact hx.2 (hsV.mp hx.1)
    · rintro rfl
      exact hy.2 (hsV.mpr hy.1)
  have sizeOfUnion (S T : Set V) : Nat.card (S ∪ T : Set V) + Nat.card (S ∩ T : Set V) =
      Nat.card S + Nat.card T := by
    simpa only [Nat.card_coe_set_eq] using Set.ncard_union_add_ncard_inter S T
  have smallIntersection {S T : Set V} (hs : S ⊆ A') (ht : T ⊆ B') :
      Nat.card (S ∩ T : Set V) ≤ 1 := by
    rw [Nat.card_coe_set_eq]
    have hinter : S ∩ T ⊆ {v} := fun _ hx ↦ hInter ⟨hs hx.1, ht hx.2⟩
    have h := Set.ncard_le_ncard hinter
    simpa using h
  have disjointCard {S T : Set V} (hs : S ⊆ A') (ht : T ⊆ B')
      (havoid : v ∉ S ∩ T) : Nat.card (S ∪ T : Set V) = Nat.card S + Nat.card T := by
    have h : S ∩ T = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have heq : x = v := hInter ⟨hs hx.1, ht hx.2⟩
      exact havoid (heq ▸ hx)
    simpa [h] using sizeOfUnion S T
  have dropCard {S : Set V} (hv : v ∈ S) : Nat.card (S \ {v} : Set V) + 1 = Nat.card S := by
    simpa only [Nat.card_coe_set_eq] using Set.ncard_sdiff_singleton_add_one hv
  have glueWithLoss {S T : Set V} (hs : S ⊆ A') (ht : T ⊆ B')
      (hFS : (G.induce S).IsAcyclic) (hFT : (G.induce T).IsAcyclic) :
      ∃ U : Set V, (G.induce U).IsAcyclic ∧ Nat.card S + Nat.card T - 1 ≤ Nat.card U := by
    by_cases hvS : v ∈ S <;> by_cases hvT : v ∈ T
    · refine ⟨S ∪ T, glue hs ht hFS hFT (by simp [hvS, hvT]), ?_⟩
      have := sizeOfUnion S T
      have := smallIntersection hs ht
      omega
    · have hsub : S \ {v} ⊆ S := Set.sdiff_subset
      have ha := hFS.embedding (G.induceHomOfLE hsub)
      have havoid : v ∉ S \ {v} := by simp
      refine ⟨_, glue (hsub.trans hs) ht ha hFT (by simp [havoid, hvT]), ?_⟩
      rw [disjointCard (hsub.trans hs) ht (fun h ↦ hvT h.2)]
      have := dropCard hvS
      omega
    · have hsub : T \ {v} ⊆ T := Set.sdiff_subset
      have ha := hFT.embedding (G.induceHomOfLE hsub)
      have havoid : v ∉ T \ {v} := by simp
      refine ⟨_, glue hs (hsub.trans ht) hFS ha (by simp [havoid, hvS]), ?_⟩
      rw [disjointCard hs (hsub.trans ht) (fun h ↦ hvS h.1)]
      have := dropCard hvT
      omega
    · refine ⟨S ∪ T, glue hs ht hFS hFT (by simp [hvS, hvT]), ?_⟩
      have := sizeOfUnion S T
      have := smallIntersection hs ht
      omega
  obtain ⟨S, hs, hFS, hsizeS⟩ := onSide A hcA (by omega)
  obtain ⟨T, ht, hFT, hsizeT⟩ := onSide B hcB (by omega)
  have hposA : 0 < Nat.card A := by letI := hcA.nonempty; exact Nat.card_pos
  have hposB : 0 < Nat.card B := by letI := hcB.nonempty; exact Nat.card_pos
  obtain ⟨S', hs', hFS', hsizeS'⟩ := onSide A' hcA' (by omega)
  obtain ⟨T', ht', hFT', hsizeT'⟩ := onSide B' hcB' (by omega)
  rw [hnA, hmA] at hsizeS'
  rw [hnB, hmB] at hsizeT'
  rcases shiXu_degree_four_cut_arithmetic _ _ _ _ _ _ _ _ hsizeS hsizeT hsizeS' hsizeT' with h | h
  · have hsV : v ∉ S := fun hv ↦ hvA (hs hv)
    have htV : v ∉ T := fun hv ↦ hvB (ht hv)
    refine ⟨S ∪ T, glue (hs.trans hA) (ht.trans hB) hFS hFT (by simp [hsV, htV]), ?_⟩
    rw [hn, hm, ccOne hconn, disjointCard (hs.trans hA) (ht.trans hB) (fun hv ↦ hsV hv.1)]
    exact h
  · obtain ⟨U, hU, hsize⟩ := glueWithLoss hs' ht' hFS' hFT'
    refine ⟨U, hU, ?_⟩
    rw [hn, hm, ccOne hconn]
    omega

/-- The two components of a degree-four cut vertex give the two smaller
    induced sides required by the gluing argument. -/
theorem shiXu_of_degree_four_cut {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hbridges : ∀ e ∈ G.edgeSet, ¬G.IsBridge e)
    (v : V) (hd : G.degree v = 4) (hc : Nat.card (G.induce {v}ᶜ).ConnectedComponent = 2)
    (ih : ∀ (W : Type u) [Finite W] (J : SimpleGraph W),
      Nat.card W < Nat.card V → HasShiXuForest J) : HasShiXuForest G := by
  obtain ⟨c₁, c₂, _, hvA, hvB, hdis, _, hsep, hcA, hcB, hcA', hcB', hnA', hnB',
    hmA', hmB', hn, hm⟩ := degree_four_deletion_sides_counts G hconn hbridges v hd hc
  let A := deletionSide G v c₁
  let B := deletionSide G v c₂
  have hInter : insert v A ∩ insert v B ⊆ {v} := by
    intro x hx
    by_contra hv
    have hne : x ≠ v := hv
    have hxa : x ∈ A := (Set.mem_insert_iff.mp hx.1).resolve_left hne
    have hxb : x ∈ B := (Set.mem_insert_iff.mp hx.2).resolve_left hne
    exact Set.disjoint_left.mp hdis hxa hxb
  have hSep : ∀ ⦃x y⦄, x ∈ insert v A → y ∈ insert v B → x ≠ v → y ≠ v → ¬G.Adj x y := by
    intro x y hx hy hxv hyv
    exact hsep ((Set.mem_insert_iff.mp hx).resolve_left hxv) ((Set.mem_insert_iff.mp hy).resolve_left hyv)
  exact shiXu_of_two_sides G hconn (Set.subset_insert v A) (Set.subset_insert v B) hInter hSep
    hvA hvB hn hm hnA' hnB' hmA' hmB' hcA hcB hcA' hcB' ih

/-- The order induction reduces to connected bridgeless subcubic graphs. -/
theorem shiXu_of_subcubic_reduction
    (subcubic : ∀ (W : Type u) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj],
      J.Connected → (∀ e ∈ J.edgeSet, ¬J.IsBridge e) → (∀ v, J.degree v ≤ 3) →
      (∀ (U : Type u) [Finite U] (K : SimpleGraph U), Nat.card U < Nat.card W → HasShiXuForest K) →
      HasShiXuForest J)
    {V : Type u} [Finite V] (G : SimpleGraph V) : HasShiXuForest G := by
  classical
  have inductionResult (n : ℕ) : ∀ (W : Type u) [Finite W] (J : SimpleGraph W),
      Nat.card W = n → HasShiXuForest J := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ J hn
      have smaller (U : Type u) [Finite U] (K : SimpleGraph U) (hU : Nat.card U < Nat.card W) :
          HasShiXuForest K := ih (Nat.card U) (hn ▸ hU) U K rfl
      by_cases hpre : J.Preconnected
      · by_cases hnonempty : Nonempty W
        · letI : Nonempty W := hnonempty
          have hconn : J.Connected := ⟨hpre⟩
          by_cases hbridge : ∃ e ∈ J.edgeSet, J.IsBridge e
          · obtain ⟨e, he, hb⟩ := hbridge
            induction e using Sym2.ind with
            | _ u v => exact shiXu_of_bridge J hconn (J.mem_edgeSet.mp he) hb smaller
          · push Not at hbridge
            letI : Fintype W := Fintype.ofFinite W
            by_cases hhigh : ∃ v, 5 ≤ J.degree v
            · obtain ⟨v, hv⟩ := hhigh
              exact shiXu_of_high_degree J hconn hbridge v hv smaller
            · have hmax (v : W) : J.degree v ≤ 4 := by
                have hn : ¬5 ≤ J.degree v := fun h ↦ hhigh ⟨v, h⟩
                omega
              by_cases hfour : ∃ v, J.degree v = 4
              · obtain ⟨v, hv⟩ := hfour
                have hk := two_mul_card_components_induce_compl_singleton_le_degree J hconn hbridge v
                by_cases htwo : Nat.card (J.induce {v}ᶜ).ConnectedComponent = 2
                · exact shiXu_of_degree_four_cut J hconn hbridge v hv htwo smaller
                · exact shiXu_of_vertex_deletion J hconn v (by omega) smaller
              · apply subcubic W J hconn hbridge _ smaller
                intro v
                have hne : J.degree v ≠ 4 := fun h ↦ hfour ⟨v, h⟩
                have hle := hmax v
                omega
        · letI : IsEmpty W := ⟨fun v ↦ hnonempty ⟨v⟩⟩
          exact ⟨Set.univ, SimpleGraph.IsAcyclic.of_subsingleton, by simp⟩
      · exact shiXu_of_smaller_components J hpre smaller
  exact inductionResult (Nat.card V) V G rfl

#print axioms shiXu_of_components
#print axioms shiXu_of_smaller_components
#print axioms shiXu_of_bridge
#print axioms shiXu_of_vertex_deletion
#print axioms shiXu_of_high_degree
#print axioms shiXu_degree_four_cut_arithmetic
#print axioms shiXu_of_two_sides
#print axioms shiXu_of_degree_four_cut
#print axioms shiXu_of_subcubic_reduction

end Graffiti66
