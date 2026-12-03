import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace Graffiti66

/-- Deleting any set of bridges preserves which vertex sets induce a forest. -/
theorem induce_isAcyclic_delete_bridges_iff {V : Type*} (G : SimpleGraph V)
    (S : Set V) (E : Set (Sym2 V)) (hE : ∀ e ∈ E, G.IsBridge e) :
    ((G.deleteEdges E).induce S).IsAcyclic ↔ (G.induce S).IsAcyclic := by
  constructor
  · intro h a p hp
    let embedding := SimpleGraph.Embedding.induce (G := G) S
    let q := p.map embedding.toHom
    have hq : q.IsCycle := hp.map embedding.injective
    have keep : ∀ e ∈ p.edges, e ∈ ((G.deleteEdges E).induce S).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj := p.adj_of_mem_edges he
        have hremain : s(u.val, v.val) ∉ E := by
          intro hremoved
          have hmem : s(u.val, v.val) ∈ q.edges := by
            change s(u.val, v.val) ∈ (p.map embedding.toHom).edges
            rw [SimpleGraph.Walk.edges_map]
            exact List.mem_map.mpr ⟨s(u, v), he, rfl⟩
          exact (hE _ hremoved).notMem_edges_of_isCycle hq hmem
        exact SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hremain⟩
    exact h (p.transfer _ keep) (hp.transfer keep)
  · intro h
    apply h.anti
    intro u v huv
    exact huv.1

/-- A forest found inside an induced subgraph lifts to the same set of
    original vertices with the same order. -/
theorem lift_induced_forest {V : Type*} (G : SimpleGraph V) (A : Set V)
    (F : Set A) (hF : ((G.induce A).induce F).IsAcyclic) :
    (G.induce (Subtype.val '' F)).IsAcyclic ∧
      Nat.card (Subtype.val '' F) = Nat.card F := by
  let e := Equiv.Set.image Subtype.val F Subtype.val_injective
  let iso : (G.induce A).induce F ≃g G.induce (Subtype.val '' F) :=
    { toEquiv := e, map_rel_iff' := Iff.rfl }
  exact ⟨iso.isAcyclic_iff.mp hF, (Nat.card_congr e).symm⟩

section Components

universe u

variable {V : Type u} (G : SimpleGraph V)

private def selectedVertices (F : (c : G.ConnectedComponent) → Set c.supp) : Set V :=
  {v | (⟨v, rfl⟩ : (G.connectedComponentMk v).supp) ∈ F (G.connectedComponentMk v)}

private theorem picked_iff (F : (c : G.ConnectedComponent) → Set c.supp)
    (c : G.ConnectedComponent) (v : c.supp) :
    v ∈ F c ↔ v.val ∈ selectedVertices G F := by
  obtain ⟨v, hv⟩ := v
  have he : G.connectedComponentMk v = c := hv
  subst c
  rfl

private def selectedEquiv (F : (c : G.ConnectedComponent) → Set c.supp) :
    (Σ c, F c) ≃ selectedVertices G F where
  toFun x := ⟨x.2.val.val, (picked_iff G F _ _).mp x.2.property⟩
  invFun v := ⟨G.connectedComponentMk v.val, ⟨⟨v.val, rfl⟩, v.property⟩⟩
  left_inv := by
    rintro ⟨c, ⟨⟨v, hv⟩, hf⟩⟩
    have he : G.connectedComponentMk v = c := hv
    subst c
    rfl
  right_inv _ := rfl

private theorem selected_isAcyclic (F : (c : G.ConnectedComponent) → Set c.supp)
    (hF : ∀ c : G.ConnectedComponent, (c.toSimpleGraph.induce (F c)).IsAcyclic) :
    (G.induce (selectedVertices G F)).IsAcyclic := by
  classical
  let S := selectedVertices G F
  let H := G.induce S
  intro a p hp
  let c := G.connectedComponentMk a.val
  let X : Set S := {v | v.val ∈ c.supp}
  have in_component (w : S) (hw : w ∈ p.support) : w ∈ X := by
    have hr : G.Reachable a.val w.val :=
      ((p.takeUntil w hw).map (SimpleGraph.Embedding.induce (G := G) S).toHom).reachable
    exact (SimpleGraph.ConnectedComponent.sound hr).symm
  let hom : H.induce X →g c.toSimpleGraph.induce (F c) :=
    { toFun := fun v ↦ ⟨⟨v.val.val, v.property⟩,
          (picked_iff G F c _).mpr v.val.property⟩
      map_rel' := id }
  have hinj : Function.Injective hom := by
    intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : F c ↦ z.val.val) he))
  have hi : (p.induce X in_component).IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective
      (f := (SimpleGraph.Embedding.induce (G := H) X).toHom) Subtype.val_injective).mp
      (by rw [SimpleGraph.Walk.map_induce]; exact hp)
  exact hF c _ (hi.map hinj)

variable [Finite V]

open scoped BigOperators in
/-- Forests in the connected components glue to an induced forest with additive order. -/
theorem glue_component_forests [Fintype G.ConnectedComponent]
    (F : (c : G.ConnectedComponent) → Set c.supp)
    (hF : ∀ c : G.ConnectedComponent, (c.toSimpleGraph.induce (F c)).IsAcyclic) :
    ∃ S : Set V, (G.induce S).IsAcyclic ∧ Nat.card S = ∑ c, Nat.card (F c) := by
  classical
  refine ⟨selectedVertices G F, selected_isAcyclic G F hF, ?_⟩
  rw [← Nat.card_congr (selectedEquiv G F), Nat.card_sigma]

open scoped BigOperators in
/-- The order of a finite graph is the sum of the orders of its components. -/
theorem component_vertex_count [Fintype G.ConnectedComponent] :
    (∑ c : G.ConnectedComponent, Nat.card c.supp) = Nat.card V := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk)

private def componentDartsEquiv :
    (Σ c : G.ConnectedComponent, c.toSimpleGraph.Dart) ≃ G.Dart where
  toFun x := ⟨(x.2.fst.val, x.2.snd.val), x.2.adj⟩
  invFun d :=
    ⟨G.connectedComponentMk d.fst,
      ⟨(⟨d.fst, rfl⟩, ⟨d.snd, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj d.adj).symm⟩),
        d.adj⟩⟩
  left_inv := by
    rintro ⟨c, ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hadj⟩⟩
    have he : G.connectedComponentMk u = c := hu
    subst c
    rfl
  right_inv := by rintro ⟨⟨u, v⟩, h⟩; rfl

open scoped BigOperators in
/-- The size of a finite graph is the sum of the sizes of its components. -/
theorem component_edge_count [Fintype G.ConnectedComponent] :
    (∑ c : G.ConnectedComponent, Nat.card c.toSimpleGraph.edgeSet) = Nat.card G.edgeSet := by
  classical
  have dart_count {W : Type u} [Finite W] (J : SimpleGraph W) :
      Nat.card J.Dart = 2 * Nat.card J.edgeSet := by
    letI : Fintype W := Fintype.ofFinite W
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← J.edgeFinset_card]
    exact J.dart_card_eq_twice_card_edges
  letI (c : G.ConnectedComponent) : Finite c.toSimpleGraph.Dart := by
    letI : Fintype c.supp := Fintype.ofFinite _
    infer_instance
  have hc := Nat.card_congr (componentDartsEquiv G)
  rw [Nat.card_sigma] at hc
  simp only [dart_count, ← Finset.mul_sum] at hc
  omega

end Components

#print axioms induce_isAcyclic_delete_bridges_iff
#print axioms lift_induced_forest
#print axioms glue_component_forests
#print axioms component_vertex_count
#print axioms component_edge_count

end Graffiti66
