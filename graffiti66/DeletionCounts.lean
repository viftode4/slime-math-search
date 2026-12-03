import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.SetTheory.Cardinal.Finite

namespace Graffiti66

/-- Deleting a vertex removes one vertex and exactly its degree many edges. -/
theorem induce_compl_singleton_counts {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    Nat.card (({v} : Set V)ᶜ : Set V) = Nat.card V - 1 ∧
      Nat.card (G.induce {v}ᶜ).edgeSet = Nat.card G.edgeSet - G.degree v := by
  classical
  constructor
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_compl_set,
      Fintype.card_unique (α := ({v} : Set V))]
  · have h := (G.card_edgeFinset_induce_compl_singleton v).trans
      (G.card_edgeFinset_deleteIncidenceSet v)
    simpa only [SimpleGraph.edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card] using h

/-- A path starting at a deleted vertex enters its remaining component through a neighbor. -/
theorem reachable_from_neighbor_in_compl_singleton {V : Type*}
    {G H : SimpleGraph V} (hHG : H ≤ G) (v : V) (x : (({v} : Set V)ᶜ : Set V))
    (hreach : H.Reachable v x) :
    ∃ y : (({v} : Set V)ᶜ : Set V), H.Adj v y ∧ (G.induce {v}ᶜ).Reachable y x := by
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hx : x.val ≠ v := fun he => x.property (Set.mem_singleton_iff.mpr he)
  have hn := p.not_nil_of_ne hx.symm
  have hadj := p.adj_snd hn
  have hv : v ∉ p.tail.support :=
    (List.nodup_cons.mp (p.cons_support_tail hn ▸ hp.support_nodup)).1
  have hsupport (w : V) (hw : w ∈ p.tail.support) : w ∈ ({v} : Set V)ᶜ := by
    simpa using (fun he : w = v => hv (he ▸ hw))
  refine ⟨⟨p.snd, hsupport _ p.tail.start_mem_support⟩, hadj, ?_⟩
  have ht := p.tail.induce ({v} : Set V)ᶜ hsupport
  exact (show (H.induce {v}ᶜ).Reachable _ x from ⟨ht⟩).mono
    (fun _ _ h => hHG h)

/-- Every component after a vertex deletion in a connected graph without bridges
contains at least two neighbors of the deleted vertex. -/
theorem two_mul_card_components_induce_compl_singleton_le_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hbridges : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (v : V) :
    2 * Nat.card (G.induce {v}ᶜ).ConnectedComponent ≤ G.degree v := by
  classical
  let H := G.induce {v}ᶜ
  let component (x : G.neighborSet v) : H.ConnectedComponent :=
    H.connectedComponentMk ⟨x, by simpa using (G.mem_neighborSet v x).mp x.property |>.ne.symm⟩
  have pair (c : H.ConnectedComponent) :
      ∃ x y : G.neighborSet v, component x = c ∧ component y = c ∧ x ≠ y := by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ w =>
      obtain ⟨x, hx, hrx⟩ := reachable_from_neighbor_in_compl_singleton le_rfl v w
        (hG v w)
      have hnonBridge := hbridges s(v, x.val) (G.mem_edgeSet.mpr hx)
      have hreach : (G.deleteEdges {s(v, x.val)}).Reachable v w :=
        hG.connected_delete_edge_of_not_isBridge hnonBridge v w
      obtain ⟨y, hy, hry⟩ := reachable_from_neighbor_in_compl_singleton
        (SimpleGraph.deleteEdges_le _) v w hreach
      have hyG := SimpleGraph.deleteEdges_adj.mp hy
      refine ⟨⟨x, hx⟩, ⟨y, hyG.1⟩, ?_, ?_, ?_⟩
      · exact SimpleGraph.ConnectedComponent.sound hrx
      · exact SimpleGraph.ConnectedComponent.sound hry
      · intro he
        have hxy : x.val = y.val := congrArg (fun z : G.neighborSet v => z.val) he
        exact hyG.2 (by simp [hxy])
  choose x y hx hy hne using pair
  let chooseNeighbor (p : H.ConnectedComponent × Bool) : G.neighborSet v :=
    if p.2 then x p.1 else y p.1
  have hcomp (p : H.ConnectedComponent × Bool) : component (chooseNeighbor p) = p.1 := by
    simp [chooseNeighbor, apply_ite, hx, hy]
  have hinj : Function.Injective chooseNeighbor := by
    rintro ⟨c, b⟩ ⟨d, b'⟩ he
    have hc := (hcomp (c, b)).symm.trans ((congrArg component he).trans (hcomp (d, b')))
    change c = d at hc
    subst d
    cases b <;> cases b' <;> simp_all [chooseNeighbor]
    exact hne c he.symm
  have hcard := Nat.card_le_card_of_injective chooseNeighbor hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_eq_fintype_card (α := G.neighborSet v), G.card_neighborSet_eq_degree] at hcard
  simpa only [Nat.mul_comm] using hcard

#print axioms induce_compl_singleton_counts
#print axioms two_mul_card_components_induce_compl_singleton_le_degree

end Graffiti66
