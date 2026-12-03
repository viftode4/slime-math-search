import DegreeModes
import Thresholds
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace Graffiti66

open scoped BigOperators

private def starAdj (x y : Fin 37) : Prop :=
  x ≠ y ∧
    ((x.val < 36 ∧ y.val < 36 ∧ x.val / 3 = y.val / 3) ∨
      (x.val = 36 ∧ y.val % 3 = 0) ∨ (y.val = 36 ∧ x.val % 3 = 0))

/-- The hub is vertex 36. Each consecutive triple has its first vertex joined to the hub. -/
def triangleStar37 : SimpleGraph (Fin 37) where
  Adj := starAdj
  symm.symm x y := by
    intro h
    obtain ⟨hne, h | h | h⟩ := h
    · exact ⟨hne.symm, Or.inl ⟨h.2.1, h.1, h.2.2.symm⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inr h)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h)⟩
  loopless.irrefl x := by
    intro hx
    exact hx.1 rfl

instance : DecidableRel triangleStar37.Adj := by
  intro x y
  change Decidable (starAdj x y)
  unfold starAdj
  infer_instance

private def starHub : Fin 37 := 36

theorem triangleStar37_connected : triangleStar37.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable triangleStar37).mpr
  refine ⟨starHub, fun x => ?_⟩
  by_cases hx : x = starHub
  · rw [hx]
  have hxlt : x.val < 36 := by
    have hne : x.val ≠ 36 := fun h => hx (Fin.ext h)
    have hlt := x.isLt
    omega
  let p : Fin 37 := ⟨3 * (x.val / 3), by omega⟩
  have hpval : p.val = 3 * (x.val / 3) := rfl
  have hplt : p.val < 36 := by omega
  have hHub : triangleStar37.Adj starHub p := by
    refine ⟨fun h => ?_, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
    have he : 36 = p.val := congrArg Fin.val h
    omega
  by_cases he : p = x
  · exact he ▸ hHub.reachable
  · have hpx : triangleStar37.Adj p x :=
      ⟨he, Or.inl ⟨hplt, hxlt, by omega⟩⟩
    exact hHub.reachable.trans hpx.reachable

private def starBlock (x : Fin 37) : Fin 13 :=
  ⟨x.val / 3, by have := x.isLt; omega⟩

private def blockCap (i : Fin 13) : ℕ := if i.val = 12 then 1 else 2

private theorem triangleStar37_block_card_le (F : Finset (Fin 37))
    (hF : (triangleStar37.induce (F : Set (Fin 37))).IsAcyclic) (i : Fin 13) :
    (F.filter (fun x => starBlock x = i)).card ≤ blockCap i := by
  let B := F.filter (fun x => starBlock x = i)
  by_cases hi : i.val = 12
  · rw [blockCap, if_pos hi]
    have hsub : B ⊆ {starHub} := by
      intro x hx
      have h := congrArg Fin.val (Finset.mem_filter.mp hx).2
      change x.val / 3 = i.val at h
      have hl := x.isLt
      exact Finset.mem_singleton.mpr (Fin.ext (show x.val = 36 by omega))
    simpa using Finset.card_le_card hsub
  · rw [blockCap, if_neg hi]
    by_contra! hToo
    change 2 < B.card at hToo
    obtain ⟨T, hTB, hT⟩ := Finset.exists_subset_card_eq (show 3 ≤ B.card by omega)
    have hTF : T ⊆ F := hTB.trans (Finset.filter_subset _ _)
    let e : (↑T : Type) ↪ (F : Set (Fin 37)) :=
      ⟨fun x => ⟨x.val, hTF x.property⟩, fun _ _ he => Subtype.ext (congrArg (fun z : (F : Set (Fin 37)) => z.val) he)⟩
    apply hF.cliqueFree (by decide : 3 ≤ 3) (T.attach.map e)
    rw [SimpleGraph.isNClique_induce_iff, Finset.map_map]
    change triangleStar37.IsNClique 3 (T.attach.map (Function.Embedding.subtype _))
    rw [Finset.attach_map_val]
    refine ⟨?_, hT⟩
    intro x hx y hy hne
    have hxi := congrArg Fin.val (Finset.mem_filter.mp (hTB hx)).2
    have hyi := congrArg Fin.val (Finset.mem_filter.mp (hTB hy)).2
    change x.val / 3 = i.val at hxi
    change y.val / 3 = i.val at hyi
    have hxlt := x.isLt
    have hylt := y.isLt
    exact ⟨hne, Or.inl ⟨by omega, by omega, hxi.trans hyi.symm⟩⟩

/-- At most two vertices from each triangle and one from the hub can belong to a forest. -/
theorem triangleStar37_forest_card_le (F : Finset (Fin 37))
    (hF : (triangleStar37.induce (F : Set (Fin 37))).IsAcyclic) : F.card ≤ 25 := by
  have hSum : F.card = ∑ i : Fin 13, (F.filter (fun x => starBlock x = i)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (starBlock x))
  rw [hSum]
  calc
    _ ≤ ∑ i : Fin 13, blockCap i :=
      Finset.sum_le_sum fun i _ => triangleStar37_block_card_le F hF i
    _ = 25 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem triangleStar37_degree_values :
    ∀ x : Fin 37, triangleStar37.degree x = 2 ∨ triangleStar37.degree x = 3 ∨
      triangleStar37.degree x = 12 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem triangleStar37_frequencies :
    frequency triangleStar37 2 = 24 ∧ frequency triangleStar37 3 = 12 ∧
      frequency triangleStar37 12 = 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem triangleStar37_degree_sum :
    (∑ x : Fin 37, triangleStar37.degree x) = 96 := by decide +kernel

theorem triangleStar37_edges : Nat.card triangleStar37.edgeSet = 48 := by
  have h := triangleStar37.sum_degrees_eq_twice_card_edges
  rw [triangleStar37_degree_sum, triangleStar37.edgeFinset_card, ← Nat.card_eq_fintype_card] at h
  omega

/-- Degree two is the unique mode even before restricting to eligible complement degrees. -/
theorem triangleStar37_unique_mode (k : ℕ) (hk : k ≠ 2) :
    frequency triangleStar37 k < frequency triangleStar37 2 := by
  obtain ⟨h2, h3, h12⟩ := triangleStar37_frequencies
  by_cases hk3 : k = 3
  · rw [hk3, h3, h2]
    decide
  by_cases hk12 : k = 12
  · rw [hk12, h12, h2]
    decide
  have hZero : frequency triangleStar37 k = 0 := by
    unfold frequency
    rw [Finset.card_filter_eq_zero_iff]
    intro x _
    have hc := triangleStar37_degree_values x
    omega
  rw [hZero, h2]
  decide

theorem triangleStar37_winsEvenMode : WinsEvenMode triangleStar37 2 := by
  refine ⟨by rw [triangleStar37_frequencies.1]; decide,
    by rw [Fintype.card_fin]; decide, ?_⟩
  intro k _ _
  by_cases hk : k = 2
  · subst k
    exact ⟨le_rfl, fun _ => le_rfl⟩
  · have hlt := triangleStar37_unique_mode k hk
    exact ⟨hlt.le, fun h => (hlt.ne h).elim⟩

/-- Both floor readings use 26, exceeding the forest bound of 25. -/
theorem triangleStar37_floor_rhs :
    floorRhs (Fintype.card (Fin 37)) (Nat.card triangleStar37.edgeSet) 2 = 26 := by
  rw [Fintype.card_fin, triangleStar37_edges]
  decide

/-- The nonports induce a matching, and the hub is isolated in this forest. -/
theorem triangleStar37_forest_card_eq :
    ∃ F : Finset (Fin 37), (triangleStar37.induce (F : Set (Fin 37))).IsAcyclic ∧
      F.card = 25 := by
  let F : Finset (Fin 37) := Finset.univ.filter (fun x => x.val % 3 ≠ 0 ∨ x.val = 36)
  let J := triangleStar37.induce (F : Set (Fin 37))
  refine ⟨F, ?_, by decide +kernel⟩
  intro x p hp
  have hKeep (v : (F : Set (Fin 37))) : v.val.val % 3 ≠ 0 ∨ v.val.val = 36 :=
    (Finset.mem_filter.mp v.property).2
  have hSub : (J.neighborSet x).Subsingleton := by
    intro y hy z hz
    change starAdj x.val y.val at hy
    change starAdj x.val z.val at hz
    have hxy : x.val.val ≠ y.val.val := fun h => hy.1 (Fin.ext h)
    have hxz : x.val.val ≠ z.val.val := fun h => hz.1 (Fin.ext h)
    have hx := hKeep x
    have hy' := hKeep y
    have hz' := hKeep z
    have hyl := y.val.isLt
    have hzl := z.val.isLt
    apply Subtype.ext
    apply Fin.ext
    unfold starAdj at hy hz
    omega
  have hTwo := hp.ncard_neighborSet_toSubgraph_eq_two p.start_mem_support
  have hLe := Set.ncard_le_ncard (p.toSubgraph.neighborSet_subset x)
  change _ ≤ (J.neighborSet x).ncard at hLe
  have hOne := Set.ncard_le_one_iff_subsingleton.mpr hSub
  omega

/-- Both ceiling readings use 28. -/
theorem triangleStar37_ceiling_rhs :
    2 * ceilDiv (Fintype.card (Fin 37) * (Fintype.card (Fin 37) - 1 - 2))
      (2 * Nat.card triangleStar37.edgeSet) = 28 := by
  rw [Fintype.card_fin, triangleStar37_edges]
  decide

#print axioms triangleStar37_connected
#print axioms triangleStar37_edges
#print axioms triangleStar37_forest_card_le
#print axioms triangleStar37_unique_mode
#print axioms triangleStar37_winsEvenMode
#print axioms triangleStar37_floor_rhs
#print axioms triangleStar37_forest_card_eq
#print axioms triangleStar37_ceiling_rhs

end Graffiti66
