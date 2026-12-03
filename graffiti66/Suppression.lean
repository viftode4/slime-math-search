import CutVertexForest
import DeletionCounts
import Mathlib.Combinatorics.SimpleGraph.Operations

namespace Graffiti66
open SimpleGraph

/-- Suppressing a vertex with exactly two neighbors preserves connectivity. -/
theorem connected_suppress {V : Type*} {G : SimpleGraph V} {v a b : V}
    (hc : G.Connected) (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b)
    (hn : ∀ ⦃x⦄, G.Adj v x → x = a ∨ x = b) :
    ((G ⊔ SimpleGraph.edge a b).induce {v}ᶜ).Connected := by
  let S : Set V := {v}ᶜ
  let J := (G ⊔ SimpleGraph.edge a b).induce S
  let a' : S := ⟨a, by simpa [S] using ha.ne.symm⟩
  let b' : S := ⟨b, by simpa [S] using hb.ne.symm⟩
  have he : J.Adj a' b' := Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩)
  have hreach (x : S) : J.Reachable a' x := by
    obtain ⟨y, hy, hyx⟩ := reachable_from_neighbor_in_compl_singleton le_rfl v x (hc v x)
    have hj : J.Reachable y x := hyx.mono (fun _ _ h ↦ Or.inl h)
    rcases hn hy with h | h
    · have hya : y = a' := Subtype.ext h
      exact hya ▸ hj
    · have hyb : y = b' := Subtype.ext h
      exact he.reachable.trans (hyb ▸ hj)
  letI : Nonempty S := ⟨a'⟩
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- Add back the suppressed vertex in the original graph. Any resulting cycle
would either already exist or yield a cycle using the synthetic edge. -/
theorem acyclic_insert_of_suppressed {V : Type*} {G : SimpleGraph V} {S : Set V} {v a b : V}
    (hv : v ∉ S) (hab : ¬G.Adj a b)
    (hn : ∀ ⦃x⦄, x ∈ S → G.Adj v x → x = a ∨ x = b)
    (hF : ((G ⊔ SimpleGraph.edge a b).induce S).IsAcyclic) : (G.induce (insert v S)).IsAcyclic := by
  classical
  intro z p hp
  let emb := SimpleGraph.Embedding.induce (G := G) (insert v S)
  let q := p.map emb.toHom
  have hq : q.IsCycle := hp.map emb.injective
  have hsupport (x : V) (hx : x ∈ q.support) : x ∈ insert v S := by
    dsimp [q] at hx
    rw [Walk.support_map] at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.property
  let G' := G ⊔ SimpleGraph.edge a b
  have hle : G ≤ G' := le_sup_left
  by_cases h : v ∈ q.support
  · let r := q.rotate v h
    have hr : r.IsCycle := hq.rotate h
    have hTail : ¬r.tail.Nil := by
      intro ht
      have hzero := Walk.length_eq_zero_iff.mpr ht
      have hlen := r.length_tail_add_one hr.not_nil
      have hthree := hr.three_le_length
      omega
    let mid := r.tail.dropLast
    have hlist : v :: (mid.support ++ [v]) = r.support :=
      (congrArg (List.cons v) (r.tail.support_dropLast_concat hTail)).trans
        (r.cons_support_tail hr.not_nil)
    have hvMid : v ∉ mid.support := by
      have hnd : (mid.support ++ [v]).Nodup := by
        simpa only [← hlist, List.tail_cons] using hr.support_nodup
      exact fun he ↦ (List.disjoint_of_nodup_append hnd) he (List.mem_singleton_self v)
    have hmid (x : V) (hx : x ∈ mid.support) : x ∈ S := by
      have hxr : x ∈ r.support := by
        rw [← hlist]
        exact List.mem_cons_of_mem v (List.mem_append_left [v] hx)
      exact (Set.mem_insert_iff.mp (hsupport x ((q.mem_support_rotate_iff v h).mp hxr))).resolve_left
        (fun he ↦ hvMid (he ▸ hx))
    have hend : r.tail.penultimate = r.penultimate :=
      (Walk.penultimate_cons_of_not_nil (r.adj_snd hr.not_nil) r.tail hTail).symm.trans
        (congrArg (fun p : G.Walk v v ↦ p.penultimate) (r.cons_tail_eq hr.not_nil))
    have hstart := hn (hmid _ mid.start_mem_support) (r.adj_snd hr.not_nil)
    have hfinish := hn (hmid _ mid.end_mem_support) ((r.tail.adj_penultimate hTail).symm)
    have hne : r.snd ≠ r.tail.penultimate := by rw [hend]; exact hr.snd_ne_penultimate
    have hedge : (SimpleGraph.edge a b).Adj r.tail.penultimate r.snd := by
      rw [SimpleGraph.edge_adj]
      rcases hstart with hs | hs <;> rcases hfinish with ht | ht
      · exact (hne (hs.trans ht.symm)).elim
      · exact ⟨Or.inr ⟨ht, hs⟩, hne.symm⟩
      · exact ⟨Or.inl ⟨ht, hs⟩, hne.symm⟩
      · exact (hne (hs.trans ht.symm)).elim
    let mid' := mid.mapLe hle
    let c := Walk.cons (show G'.Adj r.tail.penultimate r.snd from Or.inr hedge) mid'
    have hc : c.IsCycle := by
      apply (Walk.cons_isCycle_iff _ _).mpr
      refine ⟨hr.isPath_tail.dropLast.mapLe hle, ?_⟩
      intro he
      have he' : s(r.tail.penultimate, r.snd) ∈ mid.edges := by
        simpa only [mid', Walk.edges_mapLe_eq_edges] using he
      have hadj := G.mem_edgeSet.mp (mid.edges_subset_edgeSet he')
      rcases hstart with hs | hs <;> rcases hfinish with ht | ht
      · exact hne (hs.trans ht.symm)
      · exact hab (hs ▸ ht ▸ hadj.symm)
      · exact hab (ht ▸ hs ▸ hadj)
      · exact hne (hs.trans ht.symm)
    apply no_cycle_supported_in_forest hF hc
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · exact hx ▸ hmid _ mid.end_mem_support
    · exact hmid x (by simpa only [mid', Walk.support_mapLe_eq_support] using hx)
  · apply no_cycle_supported_in_forest hF (hq.mapLe hle)
    intro x hx
    have hxq : x ∈ q.support := by simpa only [Walk.support_mapLe_eq_support] using hx
    exact (Set.mem_insert_iff.mp (hsupport x hxq)).resolve_left (fun he ↦ h (he ▸ hxq))

/-- Adding an absent edge between retained vertices increases the induced edge count by one. -/
theorem edge_count_induce_sup_edge {V : Type*} [Finite V] (G : SimpleGraph V)
    {S : Set V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) (hab : ¬G.Adj a b) :
    Nat.card ((G ⊔ SimpleGraph.edge a b).induce S).edgeSet = Nat.card (G.induce S).edgeSet + 1 := by
  let a' : S := ⟨a, ha⟩
  let b' : S := ⟨b, hb⟩
  have hg : (G ⊔ SimpleGraph.edge a b).induce S = G.induce S ⊔ SimpleGraph.edge a' b' := by
    ext x y
    change (G.Adj x y ∨ (SimpleGraph.edge a b).Adj x y) ↔
      (G.Adj x y ∨ (SimpleGraph.edge a' b').Adj x y)
    simp only [SimpleGraph.edge_adj, ne_eq, Subtype.ext_iff, a', b']
  have hne' : a' ≠ b' := fun h ↦ hne (congrArg Subtype.val h)
  have hnot : s(a', b') ∉ (G.induce S).edgeSet := hab
  rw [hg, edgeSet_sup, edgeSet_edge_of_ne hne', Set.union_comm, Set.singleton_union,
    Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hnot, ← Nat.card_coe_set_eq]

#print axioms connected_suppress
#print axioms acyclic_insert_of_suppressed
#print axioms edge_count_induce_sup_edge

end Graffiti66
