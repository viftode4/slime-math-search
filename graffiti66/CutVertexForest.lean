import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace Graffiti66

private theorem walk_support_side {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hSep : ∀ ⦃x y⦄, x ∈ A \ B → y ∈ B \ A → ¬ G.Adj x y)
    {u v : V} (p : G.Walk u v)
    (hUnion : ∀ x ∈ p.support, x ∈ A ∪ B)
    (hAvoid : ∀ x ∈ p.support, x ∉ A ∩ B) :
    (∀ x ∈ p.support, x ∈ A) ∨ (∀ x ∈ p.support, x ∈ B) := by
  classical
  induction p with
  | nil =>
      simpa only [SimpleGraph.Walk.support_nil, List.mem_singleton,
        forall_eq, Set.mem_union] using hUnion _ (List.mem_singleton_self _)
  | @cons u w v h p ih =>
      have hTail (x : V) (hx : x ∈ p.support) :
          x ∈ (SimpleGraph.Walk.cons h p).support :=
        List.mem_cons_of_mem u hx
      have hu := hUnion u (SimpleGraph.Walk.cons h p).start_mem_support
      have hw := hAvoid w (hTail w p.start_mem_support)
      obtain hA | hB := ih (fun x hx => hUnion x (hTail x hx))
        (fun x hx => hAvoid x (hTail x hx))
      · have huA : u ∈ A := by
          by_contra huA
          have hwA := hA w p.start_mem_support
          exact hSep ⟨hwA, fun hwB => hw ⟨hwA, hwB⟩⟩
            ⟨hu.resolve_left huA, huA⟩ h.symm
        exact Or.inl (fun x hx => (List.mem_cons.mp hx).elim
          (fun he => he ▸ huA) (hA x))
      · have huB : u ∈ B := by
          by_contra huB
          have hwB := hB w p.start_mem_support
          exact hSep ⟨hu.resolve_right huB, huB⟩
            ⟨hwB, fun hwA => hw ⟨hwA, hwB⟩⟩ h
        exact Or.inr (fun x hx => (List.mem_cons.mp hx).elim
          (fun he => he ▸ huB) (hB x))

/-- A cycle cannot have all its vertices in an induced forest. -/
theorem no_cycle_supported_in_forest {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hForest : (G.induce S).IsAcyclic)
    {z : V} {p : G.Walk z z} (hp : p.IsCycle)
    (hSupport : ∀ x ∈ p.support, x ∈ S) : False := by
  let r := p.induce S hSupport
  have hr : (r.map (SimpleGraph.Embedding.induce (G := G) S).toHom).IsCycle := by
    simpa [r] using hp
  exact hForest r hr.of_map

/-- Two induced forests joined only at a possible common vertex form an induced forest. -/
theorem isAcyclic_induce_union_of_subsingleton_inter {V : Type*} {G : SimpleGraph V}
    {A B : Set V} (hA : (G.induce A).IsAcyclic) (hB : (G.induce B).IsAcyclic)
    (hInter : (A ∩ B).Subsingleton)
    (hSep : ∀ ⦃x y⦄, x ∈ A \ B → y ∈ B \ A → ¬ G.Adj x y) :
    (G.induce (A ∪ B)).IsAcyclic := by
  classical
  intro z p hp
  let emb := SimpleGraph.Embedding.induce (G := G) (A ∪ B)
  let q := p.map emb.toHom
  have hq : q.IsCycle := hp.map emb.injective
  have hUnion (x : V) (hx : x ∈ q.support) : x ∈ A ∪ B := by
    dsimp [q] at hx
    rw [SimpleGraph.Walk.support_map] at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.property
  by_cases h : ∃ a ∈ q.support, a ∈ A ∩ B
  · obtain ⟨a, ha, haAB⟩ := h
    let r := q.rotate a ha
    have hr : r.IsCycle := hq.rotate ha
    have hTail : ¬r.tail.Nil := by
      intro ht
      have hzero := SimpleGraph.Walk.length_eq_zero_iff.mpr ht
      have hlen := r.length_tail_add_one hr.not_nil
      have hthree := hr.three_le_length
      omega
    let mid := r.tail.dropLast
    have hSupport : a :: (mid.support ++ [a]) = r.support :=
      (congrArg (List.cons a) (r.tail.support_dropLast_concat hTail)).trans
        (r.cons_support_tail hr.not_nil)
    have hMiddle (x : V) (hx : x ∈ mid.support) : x ∈ r.support := by
      rw [← hSupport]
      exact List.mem_cons_of_mem a (List.mem_append_left [a] hx)
    have haMiddle : a ∉ mid.support := by
      have hNodup : (mid.support ++ [a]).Nodup := by
        simpa only [← hSupport, List.tail_cons] using hr.support_nodup
      exact fun ha' => (List.disjoint_of_nodup_append hNodup) ha'
        (List.mem_singleton_self a)
    obtain hMid | hMid := walk_support_side hSep mid
      (fun x hx => hUnion x ((q.mem_support_rotate_iff a ha).mp (hMiddle x hx)))
      (fun x hx hxAB => haMiddle (hInter hxAB haAB ▸ hx))
    · apply no_cycle_supported_in_forest hA hr
      intro x hx
      rw [← hSupport, List.mem_cons, List.mem_append, List.mem_singleton] at hx
      rcases hx with rfl | hx | rfl
      · exact haAB.1
      · exact hMid x hx
      · exact haAB.1
    · apply no_cycle_supported_in_forest hB hr
      intro x hx
      rw [← hSupport, List.mem_cons, List.mem_append, List.mem_singleton] at hx
      rcases hx with rfl | hx | rfl
      · exact haAB.2
      · exact hMid x hx
      · exact haAB.2
  · obtain hLeft | hRight := walk_support_side hSep q hUnion
      (fun x hx hxAB => h ⟨x, hx, hxAB⟩)
    · exact no_cycle_supported_in_forest hA hq hLeft
    · exact no_cycle_supported_in_forest hB hq hRight

#print axioms isAcyclic_induce_union_of_subsingleton_inter

end Graffiti66
