import ShiXu
import Mathlib.Combinatorics.SimpleGraph.Operations

namespace Graffiti66

/-- Deleting a vertex of degree at most three cannot disconnect a connected
bridgeless graph, provided at least one vertex remains. -/
theorem connected_induce_compl_singleton_of_degree_le_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hbridges : ∀ e ∈ G.edgeSet, ¬G.IsBridge e) (x : V)
    (hdegree : G.degree x ≤ 3) (y : (({x} : Set V)ᶜ : Set V)) :
    (G.induce {x}ᶜ).Connected := by
  let H := G.induce {x}ᶜ
  letI : Nonempty (({x} : Set V)ᶜ : Set V) := ⟨y⟩
  have hbound := two_mul_card_components_induce_compl_singleton_le_degree G hG hbridges x
  have hpos : 0 < Nat.card H.ConnectedComponent := Nat.card_pos
  have hc : Nat.card H.ConnectedComponent = 1 := by
    change 2 * Nat.card H.ConnectedComponent ≤ G.degree x at hbound
    omega
  have hs := (Nat.card_eq_one_iff_unique.mp hc).1
  exact ⟨fun a b ↦ SimpleGraph.ConnectedComponent.exact (hs.elim
    (H.connectedComponentMk a) (H.connectedComponentMk b))⟩

/-- Removing the third neighbor of a degree-three vertex leaves exactly the
two named neighbors in the induced graph. -/
theorem cubic_neighborSet_after_first_deletion {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (p a b : (({x} : Set V)ᶜ : Set V))
    (ha : G.Adj (p : V) (a : V)) (hb : G.Adj (p : V) (b : V))
    (hx : G.Adj (p : V) x) (hab : a ≠ b) (hdegree : G.degree (p : V) = 3) :
    (G.induce {x}ᶜ).neighborSet p = {a, b} := by
  classical
  have hax : (a : V) ≠ x := fun h ↦ a.property (Set.mem_singleton_iff.mpr h)
  have hbx : (b : V) ≠ x := fun h ↦ b.property (Set.mem_singleton_iff.mpr h)
  have hab' : (a : V) ≠ (b : V) := fun h ↦ hab (Subtype.ext h)
  have hneighbors : G.neighborFinset (p : V) = ({(a : V), (b : V), x} : Finset V) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr ha
      · exact (G.mem_neighborFinset _ _).mpr hb
      · exact (G.mem_neighborFinset _ _).mpr hx
    · rw [G.card_neighborFinset_eq_degree, hdegree]
      simp [hab', hax, hbx]
  ext y
  have hy : (y : V) ≠ x := fun h ↦ y.property (Set.mem_singleton_iff.mpr h)
  change G.Adj (p : V) (y : V) ↔ _
  rw [← G.mem_neighborFinset, hneighbors]
  simp [hy, Subtype.ext_iff]

/-- First deleting a degree-three neighbor and then its now-degree-two neighbor
removes two vertices and five edges. -/
theorem cubic_suppression_deletion_counts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (p a b : (({x} : Set V)ᶜ : Set V))
    (hab : a ≠ b) (hdegree : G.degree x = 3)
    (hneighbors : (G.induce {x}ᶜ).neighborSet p = {a, b}) :
    let W := (({x} : Set V)ᶜ : Set V)
    let H := G.induce {x}ᶜ
    let J := H.induce {p}ᶜ
    Nat.card (({p} : Set W)ᶜ : Set W) + 2 = Nat.card V ∧
      Nat.card J.edgeSet + 5 = Nat.card G.edgeSet := by
  classical
  dsimp only
  let W := (({x} : Set V)ᶜ : Set V)
  let H := G.induce {x}ᶜ
  letI : Fintype W := Fintype.ofFinite W
  letI : DecidableRel H.Adj := Classical.decRel _
  obtain ⟨hV, hE⟩ := induce_compl_singleton_counts G x
  obtain ⟨hW, hF⟩ := induce_compl_singleton_counts H p
  have hp : H.degree p = 2 := by
    rw [← H.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    change ((G.induce {x}ᶜ).neighborSet p).ncard = 2
    rw [hneighbors]
    simp [hab]
  have hv : 0 < Nat.card W := @Nat.card_pos _ ⟨p⟩ inferInstance
  have he : H.degree p ≤ Nat.card H.edgeSet := by
    simpa only [Nat.card_eq_fintype_card, ← H.edgeFinset_card] using H.degree_le_card_edgeFinset p
  rw [hdegree] at hE
  rw [hp] at hF he
  change Nat.card W = _ at hV
  change Nat.card H.edgeSet = _ at hE
  change Nat.card (({p} : Set W)ᶜ : Set W) = Nat.card W - 1 at hW
  change Nat.card (({p} : Set W)ᶜ : Set W) + 2 = Nat.card V ∧
    Nat.card (H.induce {p}ᶜ).edgeSet + 5 = Nat.card G.edgeSet
  omega

/-- A connected graph with complete neighborhoods is complete. -/
theorem eq_completeGraph_of_adj_neighbors {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected)
    (hclique : ∀ (v : V) {a b : V}, G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b) :
    G = SimpleGraph.completeGraph V := by
  have adjOfWalk {a b : V} (p : G.Walk a b) : a ≠ b → G.Adj a b := by
    induction p with
    | nil => exact fun h ↦ False.elim (h rfl)
    | @cons a v b h _ ih =>
      intro hab
      by_cases hvb : v = b
      · exact hvb ▸ h
      · exact hclique v h.symm (ih hvb) hab
  ext a b
  rw [SimpleGraph.top_adj]
  exact ⟨SimpleGraph.Adj.ne, fun h ↦ by
    obtain ⟨p⟩ := hconn a b
    exact adjOfWalk p h⟩

/-- In a bridgeless connected graph with at least two vertices, no vertex has
degree below two. -/
theorem two_le_degree_of_bridgeless {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hbridges : ∀ e ∈ G.edgeSet, ¬G.IsBridge e) (v : V) : 2 ≤ G.degree v := by
  classical
  have hp := hG.preconnected.degree_pos_of_nontrivial v
  by_contra h
  have hd : G.degree v = 1 := by omega
  obtain ⟨u, hadj, hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hd
  have hb := hbridges s(v, u) (G.mem_edgeSet.mpr hadj)
  obtain ⟨p⟩ := hG.connected_delete_edge_of_not_isBridge hb v u
  have hp' := SimpleGraph.deleteEdges_adj.mp (p.adj_snd (p.not_nil_of_ne hadj.ne))
  exact hp'.2 (by rw [hu p.snd hp'.1]; exact Set.mem_singleton _)

/-- The complete connected cubic graph has order four and a two-vertex induced
forest attaining the Shi–Xu bound. -/
theorem shiXuForest_of_cubic_clique_neighborhoods {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hdegree : ∀ v, G.degree v = 3)
    (hclique : ∀ (v : V) {a b : V}, G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b) :
    HasShiXuForest G := by
  classical
  obtain ⟨v⟩ := hconn.nonempty
  have htop : G = ⊤ := eq_completeGraph_of_adj_neighbors G hconn hclique
  have hcard : Fintype.card V = 4 := by
    have h : Nat.card (G.neighborSet v) = 3 := by
      rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree, hdegree]
    rw [htop, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
      SimpleGraph.complete_graph_degree] at h
    omega
  have hn : Nat.card V = 4 := by simpa only [Nat.card_eq_fintype_card] using hcard
  have he : Nat.card G.edgeSet = 6 := by
    rw [htop, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hcard]
    decide
  have hpos : 0 < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree, hdegree]
    decide
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hvw := (G.mem_neighborFinset v w).mp hw
  have hpair : Nat.card ({v, w} : Set V) = 2 := by
    rw [Nat.card_coe_set_eq]
    simp [hvw.ne]
  have hacyc : (G.induce ({v, w} : Set V)).IsAcyclic := by
    apply SimpleGraph.IsAcyclic.of_card_le_two
    rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card, hpair]
    decide
  haveI : Subsingleton G.ConnectedComponent := hconn.preconnected.subsingleton_connectedComponent
  haveI : Nonempty V := ⟨v⟩
  have hc : Nat.card G.ConnectedComponent = 1 := Nat.card_unique
  exact ⟨{v, w}, hacyc, by omega⟩

/-- A cubic vertex with two distinct named neighbors has a third neighbor. -/
theorem exists_third_neighbor_of_degree_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a b : V} (hab : a ≠ b)
    (hdegree : G.degree v = 3) : ∃ x, G.Adj v x ∧ x ≠ a ∧ x ≠ b := by
  classical
  have hc := Finset.le_card_sdiff ({a, b} : Finset V) (G.neighborFinset v)
  have hc' : 0 < (G.neighborFinset v \ ({a, b} : Finset V)).card := by
    rw [G.card_neighborFinset_eq_degree, hdegree] at hc
    have hp : ({a, b} : Finset V).card = 2 := by simp [hab]
    rw [hp] at hc
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hc'
  have ⟨hxa, hxb⟩ := Finset.mem_sdiff.mp hx
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxb
  exact ⟨x, (G.mem_neighborFinset v x).mp hxa, hxb⟩

/-- The Shi–Xu bound holds on a graph with at most one vertex. -/
theorem shiXuForest_of_subsingleton {V : Type*} [Finite V] [Subsingleton V]
    (G : SimpleGraph V) : HasShiXuForest G := by
  refine ⟨Set.univ, SimpleGraph.IsAcyclic.of_subsingleton, ?_⟩
  rw [Nat.card_congr (Equiv.Set.univ V)]
  omega

#print axioms connected_induce_compl_singleton_of_degree_le_three
#print axioms cubic_neighborSet_after_first_deletion
#print axioms cubic_suppression_deletion_counts
#print axioms shiXuForest_of_cubic_clique_neighborhoods
#print axioms two_le_degree_of_bridgeless
#print axioms exists_third_neighbor_of_degree_three
#print axioms shiXuForest_of_subsingleton

end Graffiti66
