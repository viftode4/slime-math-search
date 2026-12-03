import DeletionCounts
import Mathlib.Data.Set.Card

namespace Graffiti66

private theorem walk_reaches_boundary {V : Type*} {G K : SimpleGraph V} (hKG : K ≤ G)
    {S : Set V} {x y : V} (p : K.Walk x y) (hx : x ∈ Sᶜ) (hy : y ∈ S) :
    ∃ (a : (Sᶜ : Set V)) (b : S), K.Adj a.val b.val ∧
      (G.induce Sᶜ).Reachable ⟨x, hx⟩ a := by
  classical
  induction p with
  | nil => exact (hx hy).elim
  | @cons x z y h p ih =>
    by_cases hz : z ∈ S
    · exact ⟨⟨x, hx⟩, ⟨z, hz⟩, h, SimpleGraph.Reachable.rfl⟩
    · obtain ⟨a, b, hab, hr⟩ := ih hz hy
      have hStep : (G.induce Sᶜ).Adj ⟨x, hx⟩ ⟨z, hz⟩ := hKG h
      exact ⟨a, b, hab, hStep.reachable.trans hr⟩

private theorem out_neighbor_card_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq V] {a b z : V} {S : Finset V}
    (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S) (hza : G.Adj z a) (hzb : G.Adj z b) :
    (G.neighborFinset z \ S).card ≤ G.degree z - 2 := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset z := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with he | he
    · rw [he]
      exact (G.mem_neighborFinset z a).mpr hza
    · rw [he]
      exact (G.mem_neighborFinset z b).mpr hzb
  have hsub' : G.neighborFinset z \ S ⊆ G.neighborFinset z \ {a, b} := by
    intro x hx
    simp only [Finset.mem_sdiff] at hx ⊢
    refine ⟨hx.1, fun h => hx.2 ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact ha
    · exact hb
  calc
    _ ≤ (G.neighborFinset z \ {a, b}).card := Finset.card_le_card hsub'
    _ = _ := by
      rw [Finset.card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree]
      simp [hab]

/-- A degree-two vertex in a triangle forces exactly two edges to the rest of a
    connected bridgeless subcubic graph, one at each of its neighbors. -/
theorem triangle_boundary {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hbridges : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (hMax : ∀ z, G.degree z ≤ 3) {v u w : V} (hd : G.degree v = 2)
    (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : G.Adj u w)
    (hNonempty : (({v, u, w} : Set V)ᶜ).Nonempty) :
    let S : Set V := {v, u, w}
    ∃ a b : (Sᶜ : Set V),
      G.Adj u a.val ∧ G.Adj w b.val ∧
      (∀ (x : V) (_ : x ∈ S) (z : (Sᶜ : Set V)), G.Adj x z.val →
        (x = u ∧ z = a) ∨ (x = w ∧ z = b)) ∧
      (G.induce Sᶜ).Connected := by
  classical
  let S : Set V := {v, u, w}
  let H := G.induce Sᶜ
  let Q := S.toFinset
  have hQ {x : V} : x ∈ Q ↔ x ∈ S := Set.mem_toFinset
  have hv : v ∈ S := by simp [S]
  have hu : u ∈ S := by simp [S]
  have hw : w ∈ S := by simp [S]
  have hv0 : (G.neighborFinset v \ Q).card = 0 := by
    have h : (G.neighborFinset v \ Q).card ≤ G.degree v - 2 :=
      out_neighbor_card_le (S := Q) huw.ne (hQ.mpr hu) (hQ.mpr hw) hvu hvw
    omega
  have hu1 : (G.neighborFinset u \ Q).card ≤ 1 := by
    have h : (G.neighborFinset u \ Q).card ≤ G.degree u - 2 :=
      out_neighbor_card_le (S := Q) hvw.ne (hQ.mpr hv) (hQ.mpr hw) hvu.symm huw
    have hm := hMax u
    omega
  have hw1 : (G.neighborFinset w \ Q).card ≤ 1 := by
    have h : (G.neighborFinset w \ Q).card ≤ G.degree w - 2 :=
      out_neighbor_card_le (S := Q) hvu.ne (hQ.mpr hv) (hQ.mpr hu) hvw.symm huw.symm
    have hm := hMax w
    omega
  have hmem {z : V} {a : (Sᶜ : Set V)} (ha : G.Adj z a.val) :
      a.val ∈ G.neighborFinset z \ Q :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset z a.val).mpr ha,
      fun h => a.property (hQ.mp h)⟩
  have hPort {x : V} (hx : x ∈ S) {a : (Sᶜ : Set V)} (hadj : G.Adj x a.val) :
      x = u ∨ x = w := by
    change x = v ∨ x = u ∨ x = w at hx
    rcases hx with rfl | hx
    · have h := hmem hadj
      rw [Finset.card_eq_zero.mp hv0] at h
      exact (Finset.notMem_empty _ h).elim
    · exact hx
  have huUniq {a b : (Sᶜ : Set V)} (ha : G.Adj u a.val) (hb : G.Adj u b.val) : a = b :=
    Subtype.ext (Finset.card_le_one_iff.mp hu1 (hmem ha) (hmem hb))
  have hwUniq {a b : (Sᶜ : Set V)} (ha : G.Adj w a.val) (hb : G.Adj w b.val) : a = b :=
    Subtype.ext (Finset.card_le_one_iff.mp hw1 (hmem ha) (hmem hb))
  have hTwo (x : (Sᶜ : Set V)) :
      ∃ a b : (Sᶜ : Set V), G.Adj u a.val ∧ G.Adj w b.val ∧ H.Reachable x a := by
    obtain ⟨p⟩ := hG x.val v
    obtain ⟨a, r, har, hra⟩ := walk_reaches_boundary le_rfl p x.property hv
    let e := s(a.val, r.val)
    obtain ⟨q⟩ := hG.connected_delete_edge_of_not_isBridge
      (hbridges e (G.mem_edgeSet.mpr har)) x.val v
    obtain ⟨b, t, hbt, hrb⟩ := walk_reaches_boundary (SimpleGraph.deleteEdges_le _) q x.property hv
    have hbt' := SimpleGraph.deleteEdges_adj.mp hbt
    have hne : r.val ≠ t.val := by
      intro he
      have hr := hPort r.property har.symm
      have hab : a = b := by
        rcases hr with h | h
        · exact huUniq (h ▸ har.symm) ((he.symm.trans h) ▸ hbt'.1.symm)
        · exact hwUniq (h ▸ har.symm) ((he.symm.trans h) ▸ hbt'.1.symm)
      exact hbt'.2 (by simp [hab, he])
    obtain hr | hr := hPort r.property har.symm
    · have ht := (hPort t.property hbt'.1.symm).resolve_left (fun ht => hne (hr.trans ht.symm))
      exact ⟨a, b, hr ▸ har.symm, ht ▸ hbt'.1.symm, hra⟩
    · have ht := (hPort t.property hbt'.1.symm).resolve_right (fun ht => hne (hr.trans ht.symm))
      exact ⟨b, a, ht ▸ hbt'.1.symm, hr ▸ har.symm, hrb⟩
  obtain ⟨x, hx⟩ := hNonempty
  obtain ⟨a, b, ha, hb, _⟩ := hTwo ⟨x, hx⟩
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · intro z hz y hzy
    obtain h | h := hPort hz hzy
    · exact Or.inl ⟨h, huUniq (h ▸ hzy) ha⟩
    · exact Or.inr ⟨h, hwUniq (h ▸ hzy) hb⟩
  · apply (SimpleGraph.connected_iff_exists_forall_reachable H).mpr
    refine ⟨a, fun y => ?_⟩
    obtain ⟨a', _, ha', _, hy⟩ := hTwo y
    exact (huUniq ha' ha ▸ hy).symm

/-- Deleting a triangle containing a degree-two vertex in a connected bridgeless subcubic
    graph leaves a connected graph whenever there is a vertex outside the triangle. -/
theorem subcubic_triangle_delete {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hbridges : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (hMax : ∀ z, G.degree z ≤ 3) {v u w : V} (hd : G.degree v = 2)
    (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : G.Adj u w)
    (hNonempty : (({v, u, w} : Set V)ᶜ).Nonempty) :
    let S : Set V := ({v, u, w} : Set V)ᶜ
    (G.induce S).Connected ∧ Nat.card S = Nat.card V - 3 ∧
      Nat.card G.edgeSet = Nat.card (G.induce S).edgeSet + 5 := by
  classical
  let T : Set V := {v, u, w}
  let S : Set V := Tᶜ
  let H := G.induce S
  obtain ⟨a, b, ha, hb, hBoundary, hConn⟩ :=
    triangle_boundary hG hbridges hMax hd hvu hvw huw hNonempty
  have hv : v ∈ T := by simp [T]
  have hu : u ∈ T := by simp [T]
  have hw : w ∈ T := by simp [T]
  have hav : a.val ≠ v := fun h => a.property (h.symm ▸ hv)
  have hau : a.val ≠ u := fun h => a.property (h.symm ▸ hu)
  have haw : a.val ≠ w := fun h => a.property (h.symm ▸ hw)
  have hbv : b.val ≠ v := fun h => b.property (h.symm ▸ hv)
  have hbu : b.val ≠ u := fun h => b.property (h.symm ▸ hu)
  have hbw : b.val ≠ w := fun h => b.property (h.symm ▸ hw)
  have hOrder : Nat.card S = Nat.card V - 3 := by
    change (Tᶜ).ncard = Nat.card V - 3
    rw [Set.ncard_compl T]
    have hTC : T.ncard = 3 := by
      simp [T, Set.ncard_insert_of_notMem, hvu.ne, hvw.ne, huw.ne]
    rw [hTC]
  let E : Set (Sym2 V) := {s(v,u), s(v,w), s(u,w), s(u,a.val), s(w,b.val)}
  let f := (Function.Embedding.subtype (· ∈ S)).sym2Map
  have hImage : H.spanningCoe.edgeSet = f '' H.edgeSet := H.edgeSet_map _
  have hSpan (x y : V) :
      H.spanningCoe.Adj x y ↔ x ∈ S ∧ y ∈ S ∧ G.Adj x y := by
    constructor
    · intro h
      obtain ⟨x', y', hxy, rfl, rfl⟩ := (SimpleGraph.map_adj _ H x y).mp h
      exact ⟨x'.property, y'.property, hxy⟩
    · rintro ⟨hx, hy, hadj⟩
      exact (SimpleGraph.map_adj _ H x y).mpr ⟨⟨x, hx⟩, ⟨y, hy⟩, hadj, rfl, rfl⟩
  have hPartition : G.edgeSet = H.spanningCoe.edgeSet ∪ E := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · intro he
        have hxy := G.mem_edgeSet.mp he
        by_cases hx : x ∈ T
        · by_cases hy : y ∈ T
          · right
            change x = v ∨ x = u ∨ x = w at hx
            change y = v ∨ y = u ∨ y = w at hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
              first | exact (hxy.ne rfl).elim | simp [E]
          · right
            obtain ⟨rfl, hh⟩ | ⟨rfl, hh⟩ := hBoundary x hx ⟨y, hy⟩ hxy
            · have heq : y = a.val := congrArg Subtype.val hh
              simp [heq, E]
            · have heq : y = b.val := congrArg Subtype.val hh
              simp [heq, E]
        · by_cases hy : y ∈ T
          · right
            obtain ⟨rfl, hh⟩ | ⟨rfl, hh⟩ := hBoundary y hy ⟨x, hx⟩ hxy.symm
            · have heq : x = a.val := congrArg Subtype.val hh
              simp [heq, E]
            · have heq : x = b.val := congrArg Subtype.val hh
              simp [heq, E]
          · exact Or.inl (H.spanningCoe.mem_edgeSet.mpr ((hSpan x y).mpr ⟨hx, hy, hxy⟩))
      · rintro (he | he)
        · exact G.mem_edgeSet.mpr ((hSpan x y).mp (H.spanningCoe.mem_edgeSet.mp he)).2.2
        · change s(x,y) = s(v,u) ∨ s(x,y) = s(v,w) ∨ s(x,y) = s(u,w) ∨
            s(x,y) = s(u,a.val) ∨ s(x,y) = s(w,b.val) at he
          rcases he with he | he | he | he | he <;> rw [he] <;> apply G.mem_edgeSet.mpr
          · exact hvu
          · exact hvw
          · exact huw
          · exact ha
          · exact hb
  have hDisjoint : Disjoint H.spanningCoe.edgeSet E := by
    refine Set.disjoint_left.mpr ?_
    intro e he heE
    change e = s(v,u) ∨ e = s(v,w) ∨ e = s(u,w) ∨
      e = s(u,a.val) ∨ e = s(w,b.val) at heE
    rcases heE with rfl | rfl | rfl | rfl | rfl
    · exact ((hSpan v u).mp (H.spanningCoe.mem_edgeSet.mp he)).1 hv
    · exact ((hSpan v w).mp (H.spanningCoe.mem_edgeSet.mp he)).1 hv
    · exact ((hSpan u w).mp (H.spanningCoe.mem_edgeSet.mp he)).1 hu
    · exact ((hSpan u a.val).mp (H.spanningCoe.mem_edgeSet.mp he)).1 hu
    · exact ((hSpan w b.val).mp (H.spanningCoe.mem_edgeSet.mp he)).1 hw
  have hE : E.ncard = 5 := by
    simp [E, Set.ncard_insert_of_notMem, hvu.ne, hvw.ne,
      huw.ne, haw, Ne.symm hvu.ne, Ne.symm huw.ne, Ne.symm hav, Ne.symm hau, Ne.symm haw, Ne.symm hbv,
      Ne.symm hbu, Ne.symm hbw]
  refine ⟨hConn, hOrder, ?_⟩
  change G.edgeSet.ncard = H.edgeSet.ncard + 5
  rw [hPartition, Set.ncard_union_eq hDisjoint, hE, hImage,
    Set.ncard_image_of_injective H.edgeSet f.injective]

#print axioms triangle_boundary
#print axioms subcubic_triangle_delete

end Graffiti66
