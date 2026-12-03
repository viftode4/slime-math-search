import DeletionCounts
import ForestGluing
import Mathlib.Data.Set.Card

namespace Graffiti66

/-- The vertices of a component after deleting `v`, viewed in the original graph. -/
def deletionSide {V : Type*} (G : SimpleGraph V) (v : V)
    (c : (G.induce {v}ᶜ).ConnectedComponent) : Set V :=
  Subtype.val '' c.supp

private theorem not_mem_deletionSide {V : Type*} (G : SimpleGraph V) (v : V)
    (c : (G.induce {v}ᶜ).ConnectedComponent) : v ∉ deletionSide G v c := by
  rintro ⟨x, _, hx⟩
  exact x.property (Set.mem_singleton_iff.mpr hx)

private noncomputable def deletionSideIso {V : Type*} (G : SimpleGraph V) (v : V)
    (c : (G.induce {v}ᶜ).ConnectedComponent) :
    c.toSimpleGraph ≃g G.induce (deletionSide G v c) where
  toEquiv := Equiv.Set.image Subtype.val c.supp Subtype.val_injective
  map_rel_iff' := Iff.rfl

private theorem deletionSide_no_adj {V : Type*} {G : SimpleGraph V} {v : V}
    {c₁ c₂ : (G.induce {v}ᶜ).ConnectedComponent} (hne : c₁ ≠ c₂)
    {x y : V} (hx : x ∈ deletionSide G v c₁) (hy : y ∈ deletionSide G v c₂) :
    ¬ G.Adj x y := by
  rintro hadj
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  exact hne (hx'.symm.trans ((
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (show (G.induce {v}ᶜ).Adj x' y' from hadj)).trans hy'))

private theorem deletionSide_disjoint {V : Type*} {G : SimpleGraph V} {v : V}
    {c₁ c₂ : (G.induce {v}ᶜ).ConnectedComponent} (hne : c₁ ≠ c₂) :
    Disjoint (deletionSide G v c₁) (deletionSide G v c₂) := by
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨u, hu, rfl⟩ ⟨w, hw, he⟩
  have hw' : w = u := Subtype.ext he
  subst w
  exact hne (hu.symm.trans hw)

private theorem deletionSide_union {V : Type*} {G : SimpleGraph V} {v : V}
    {c₁ c₂ : (G.induce {v}ᶜ).ConnectedComponent} (hc : ∀ c, c = c₁ ∨ c = c₂) :
    deletionSide G v c₁ ∪ deletionSide G v c₂ = ({v} : Set V)ᶜ := by
  ext x
  constructor
  · intro hx he
    have he' := Set.mem_singleton_iff.mp he
    rw [he'] at hx
    exact hx.elim (not_mem_deletionSide G v c₁) (not_mem_deletionSide G v c₂)
  · intro hx
    let x' : (({v} : Set V)ᶜ : Set V) := ⟨x, hx⟩
    obtain h | h := hc ((G.induce {v}ᶜ).connectedComponentMk x')
    · exact Or.inl ⟨x', h, rfl⟩
    · exact Or.inr ⟨x', h, rfl⟩

private abbrev NeighborsOn {V : Type*} (G : SimpleGraph V) (v : V) (S : Set V) :=
  {x : G.neighborSet v // x.val ∈ S}

private theorem neighbor_reaches_side {V : Type*} {G H : SimpleGraph V}
    (hHG : H ≤ G) (v : V) (c : (G.induce {v}ᶜ).ConnectedComponent)
    (w : c.supp) (hReach : H.Reachable v w.val) :
    ∃ x : V, H.Adj v x ∧ x ∈ deletionSide G v c := by
  obtain ⟨p, hp⟩ := hReach.exists_isPath
  have hn := p.not_nil_of_ne (show v ≠ w.val.val from by
    intro he
    exact w.val.property (Set.mem_singleton_iff.mpr he.symm))
  have hv : v ∉ p.tail.support :=
    (List.nodup_cons.mp (p.cons_support_tail hn ▸ hp.support_nodup)).1
  have hs (x : V) (hx : x ∈ p.tail.support) : x ∈ ({v} : Set V)ᶜ := by
    simpa using (fun he : x = v => hv (he ▸ hx))
  let x : (({v} : Set V)ᶜ : Set V) := ⟨p.snd, hs _ p.tail.start_mem_support⟩
  have hr : (G.induce {v}ᶜ).Reachable x w.val :=
    (show (H.induce {v}ᶜ).Reachable x w.val from ⟨p.tail.induce _ hs⟩).mono
      (fun _ _ h => hHG h)
  exact ⟨x, p.adj_snd hn, x, (SimpleGraph.ConnectedComponent.sound hr).trans w.property, rfl⟩

private theorem two_le_card_neighborsOn_deletionSide {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hbridges : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (v : V) (c : (G.induce {v}ᶜ).ConnectedComponent) :
    2 ≤ Nat.card (NeighborsOn G v (deletionSide G v c)) := by
  obtain ⟨w, hw⟩ := c.nonempty_supp
  obtain ⟨x, hx, hxS⟩ := neighbor_reaches_side le_rfl v c ⟨w, hw⟩ (hG v w)
  have he := hbridges s(v, x) (G.mem_edgeSet.mpr hx)
  obtain ⟨y, hy, hyS⟩ := neighbor_reaches_side (SimpleGraph.deleteEdges_le _) v c ⟨w, hw⟩
    (hG.connected_delete_edge_of_not_isBridge he v w)
  have hy' := SimpleGraph.deleteEdges_adj.mp hy
  have hxy : x ≠ y := by
    rintro rfl
    exact hy'.2 (Set.mem_singleton _)
  let f (b : Bool) : NeighborsOn G v (deletionSide G v c) :=
    if b then ⟨⟨x, hx⟩, hxS⟩ else ⟨⟨y, hy'.1⟩, hyS⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hab' := congrArg (fun z : NeighborsOn G v (deletionSide G v c) => z.val.val) hab
    cases a <;> cases b <;> simp_all [f, hxy.symm]
  simpa only [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] using
    Nat.card_le_card_of_injective f hf

private theorem card_neighborsOn_add {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {S T : Set V}
    (hdisj : Disjoint S T) (hUnion : S ∪ T = ({v} : Set V)ᶜ) :
    Nat.card (NeighborsOn G v S) + Nat.card (NeighborsOn G v T) = G.degree v := by
  classical
  have hCompl (x : G.neighborSet v) : (x.val ∉ S) = (x.val ∈ T) := by
    apply propext
    have hx : x.val ∈ S ∪ T := by
      rw [hUnion]
      exact fun he => (show G.Adj v x.val from x.property).ne (Set.mem_singleton_iff.mp he).symm
    exact ⟨hx.resolve_left, fun ht hs => Set.disjoint_left.mp hdisj hs ht⟩
  let e : (NeighborsOn G v S ⊕ NeighborsOn G v T) ≃ G.neighborSet v :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivProp (funext hCompl)).symm).trans
      (Equiv.sumCompl (fun x : G.neighborSet v => x.val ∈ S))
  simpa only [Nat.card_sum, Nat.card_eq_fintype_card (α := G.neighborSet v),
    G.card_neighborSet_eq_degree] using Nat.card_congr e

private theorem insert_vertex_counts {V : Type*} [Fintype V] {G : SimpleGraph V}
    (v : V) {S : Set V} (hv : v ∉ S) :
    Nat.card (insert v S : Set V) = Nat.card S + 1 ∧
      Nat.card (G.induce (insert v S)).edgeSet =
        Nat.card (G.induce S).edgeSet + Nat.card (NeighborsOn G v S) := by
  classical
  constructor
  · exact Set.ncard_insert_of_notMem hv
  · let J := G.induce (insert v S)
    let w : (insert v S : Set V) := ⟨v, Set.mem_insert _ _⟩
    have hset (x : (insert v S : Set V)) : (x ∈ ({w} : Set ↥(insert v S : Set V))ᶜ) = (x.val ∈ S) := by
      apply propext
      constructor
      · intro hx
        have hne : x.val ≠ v := fun h => hx (Set.mem_singleton_iff.mpr (Subtype.ext h))
        exact (Set.mem_insert_iff.mp x.property).resolve_left hne
      · intro hx he
        have he' : x.val = v := congrArg Subtype.val (Set.mem_singleton_iff.mp he)
        exact hv (he' ▸ hx)
    let i : (J.induce {w}ᶜ) ≃g G.induce S :=
      { toEquiv :=
          { toFun := fun x => ⟨x.val.val, (hset x.val) ▸ x.property⟩
            invFun := fun x => ⟨⟨x.val, Set.mem_insert_of_mem _ x.property⟩,
              (hset _).symm ▸ x.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        map_rel_iff' := Iff.rfl }
    let e : J.neighborSet w ≃ NeighborsOn G v S :=
      { toFun := fun x => ⟨⟨x.val.val, x.property⟩,
          (Set.mem_insert_iff.mp x.val.property).resolve_left
            (show G.Adj v x.val.val from x.property).ne.symm⟩
        invFun := fun x => ⟨⟨x.val.val, Set.mem_insert_of_mem _ x.property⟩, x.val.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hdeg := Nat.card_congr e
    rw [Nat.card_eq_fintype_card (α := J.neighborSet w), J.card_neighborSet_eq_degree] at hdeg
    have hedge := Nat.card_congr i.mapEdgeSet
    have hdel := (induce_compl_singleton_counts J w).2
    have hle : J.degree w ≤ Nat.card J.edgeSet := by
      simpa only [Nat.card_eq_fintype_card, ← J.edgeFinset_card] using J.degree_le_card_edgeFinset w
    change Nat.card J.edgeSet = _ + _
    omega

private theorem connected_induce_insert {V : Type*} {G : SimpleGraph V} {v : V}
    {S : Set V} (hS : (G.induce S).Connected) (hNeighbor : Nonempty (NeighborsOn G v S)) :
    (G.induce (insert v S)).Connected := by
  obtain ⟨x⟩ := hNeighbor
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let w : (insert v S : Set V) := ⟨v, Set.mem_insert _ _⟩
  let xS : S := ⟨x.val.val, x.property⟩
  let emb := G.induceHomOfLE (Set.subset_insert v S)
  refine ⟨w, fun y => ?_⟩
  obtain he | hy := Set.mem_insert_iff.mp y.property
  · have hy' : y = w := Subtype.ext he
    subst y
    exact SimpleGraph.Reachable.rfl
  · let yS : S := ⟨y.val, hy⟩
    have hAdj : (G.induce (insert v S)).Adj w (emb xS) := x.val.property
    exact hAdj.reachable.trans ((hS xS yS).map emb.toHom)

/-- The components of a two-component deletion, as ambient sets, and the counts
needed when both components attach to a degree-four vertex. -/
theorem degree_four_deletion_sides_counts {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hbridges : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (v : V) (hd : G.degree v = 4) (hc : Nat.card (G.induce {v}ᶜ).ConnectedComponent = 2) :
    ∃ c₁ c₂ : (G.induce {v}ᶜ).ConnectedComponent,
      let S := deletionSide G v c₁
      let T := deletionSide G v c₂
      c₁ ≠ c₂ ∧ v ∉ S ∧ v ∉ T ∧ Disjoint S T ∧
        S ∪ T = ({v} : Set V)ᶜ ∧
        (∀ ⦃x y⦄, x ∈ S → y ∈ T → ¬ G.Adj x y) ∧
        (G.induce S).Connected ∧ (G.induce T).Connected ∧
        (G.induce (insert v S)).Connected ∧ (G.induce (insert v T)).Connected ∧
        Nat.card (insert v S : Set V) = Nat.card S + 1 ∧
        Nat.card (insert v T : Set V) = Nat.card T + 1 ∧
        Nat.card (G.induce (insert v S)).edgeSet = Nat.card (G.induce S).edgeSet + 2 ∧
        Nat.card (G.induce (insert v T)).edgeSet = Nat.card (G.induce T).edgeSet + 2 ∧
        Nat.card V = Nat.card S + Nat.card T + 1 ∧
        Nat.card G.edgeSet = Nat.card (G.induce S).edgeSet + Nat.card (G.induce T).edgeSet + 4 := by
  classical
  let H := G.induce {v}ᶜ
  obtain ⟨c₁, c₂, hne, hall⟩ := Nat.card_eq_two_iff.mp hc
  let S := deletionSide G v c₁
  let T := deletionSide G v c₂
  have hall' (c : H.ConnectedComponent) : c = c₁ ∨ c = c₂ := by
    have h : c ∈ ({c₁, c₂} : Set H.ConnectedComponent) := by rw [hall]; exact Set.mem_univ c
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h
  have hu : S ∪ T = ({v} : Set V)ᶜ := deletionSide_union hall'
  have hdis : Disjoint S T := deletionSide_disjoint hne
  have hS : v ∉ S := not_mem_deletionSide G v c₁
  have hT : v ∉ T := not_mem_deletionSide G v c₂
  have hSconn : (G.induce S).Connected :=
    (deletionSideIso G v c₁).connected_iff.mp c₁.connected_toSimpleGraph
  have hTconn : (G.induce T).Connected :=
    (deletionSideIso G v c₂).connected_iff.mp c₂.connected_toSimpleGraph
  have hnS : 2 ≤ Nat.card (NeighborsOn G v S) :=
    two_le_card_neighborsOn_deletionSide hG hbridges v c₁
  have hnT : 2 ≤ Nat.card (NeighborsOn G v T) :=
    two_le_card_neighborsOn_deletionSide hG hbridges v c₂
  have hsum := card_neighborsOn_add G v hdis hu
  have hnS' : Nat.card (NeighborsOn G v S) = 2 := by omega
  have hnT' : Nat.card (NeighborsOn G v T) = 2 := by omega
  have hS' := insert_vertex_counts (G := G) v hS
  have hT' := insert_vertex_counts (G := G) v hT
  have hdel := induce_compl_singleton_counts G v
  have hCountV : Nat.card S + Nat.card T = Nat.card (({v} : Set V)ᶜ : Set V) := by
    change S.ncard + T.ncard = (({v} : Set V)ᶜ).ncard
    rw [← hu, Set.ncard_union_eq hdis]
  letI : Nonempty V := ⟨v⟩
  have hVpos : 0 < Nat.card V := Nat.card_pos
  letI : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hAll : (Finset.univ : Finset H.ConnectedComponent) = {c₁, c₂} := by
    ext c
    simp [hall' c]
  have hCountE := component_edge_count H
  rw [hAll, Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at hCountE
  have hEc₁ := Nat.card_congr (deletionSideIso G v c₁).mapEdgeSet
  have hEc₂ := Nat.card_congr (deletionSideIso G v c₂).mapEdgeSet
  have hGE : G.degree v ≤ Nat.card G.edgeSet := by
    simpa only [Nat.card_eq_fintype_card, ← G.edgeFinset_card] using G.degree_le_card_edgeFinset v
  refine ⟨c₁, c₂, hne, hS, hT, hdis, hu, fun _ _ => deletionSide_no_adj hne,
    hSconn, hTconn, ?_, ?_, hS'.1, hT'.1, ?_, ?_, ?_, ?_⟩
  · have hpos : 0 < Nat.card (NeighborsOn G v S) := by omega
    exact connected_induce_insert hSconn (Nat.card_pos_iff.mp hpos).1
  · have hpos : 0 < Nat.card (NeighborsOn G v T) := by omega
    exact connected_induce_insert hTconn (Nat.card_pos_iff.mp hpos).1
  · rw [← hnS', ← hS'.2]
  · rw [← hnT', ← hT'.2]
  · have hv' := hdel.1
    change Nat.card V = Nat.card S + Nat.card T + 1
    omega
  · have he' := hdel.2
    change Nat.card H.edgeSet = Nat.card G.edgeSet - G.degree v at he'
    change Nat.card c₁.toSimpleGraph.edgeSet = Nat.card (G.induce S).edgeSet at hEc₁
    change Nat.card c₂.toSimpleGraph.edgeSet = Nat.card (G.induce T).edgeSet at hEc₂
    change Nat.card G.edgeSet = Nat.card (G.induce S).edgeSet + Nat.card (G.induce T).edgeSet + 4
    omega

#print axioms degree_four_deletion_sides_counts

end Graffiti66
