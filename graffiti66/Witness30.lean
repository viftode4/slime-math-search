import DegreeModes
import Thresholds
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace Graffiti66

open scoped BigOperators

private def pathForward30 (x y : Fin 30) : Prop :=
  x < y ∧
    ((y.val < 27 ∧ x.val / 3 = y.val / 3) ∨
      (y.val < 27 ∧ x.val % 3 = 0 ∧ y.val = x.val + 3) ∨
      (x.val = 0 ∧ y.val = 27) ∨ (x.val = 12 ∧ y.val = 28) ∨ (x.val = 24 ∧ y.val = 29))

/-- Nine consecutive triples form triangles. Their first vertices form a path.
The final three vertices are leaves at the first, fifth and ninth ports. -/
def witness30 : SimpleGraph (Fin 30) where
  Adj x y := pathForward30 x y ∨ pathForward30 y x
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ h.elim (fun h ↦ (lt_irrefl x) h.1) (fun h ↦ (lt_irrefl x) h.1)⟩

private instance : DecidableRel pathForward30 := by
  intro x y
  unfold pathForward30
  infer_instance

instance : DecidableRel witness30.Adj := by
  intro x y
  change Decidable (pathForward30 x y ∨ pathForward30 y x)
  infer_instance

private def parent30 (v : Fin 30) : Fin 30 :=
  if v.val = 27 then 0
  else if v.val = 28 then 12
  else if v.val = 29 then 24
  else if v.val % 3 = 0 then ⟨v.val - 3, by have := v.isLt; omega⟩
  else ⟨3 * (v.val / 3), by have := v.isLt; omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem parent30_correct :
    ∀ v : Fin 30, v ≠ 0 → witness30.Adj v (parent30 v) ∧ (parent30 v).val < v.val := by
  decide +kernel

theorem witness30_connected : witness30.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable witness30).mpr
  refine ⟨0, fun v ↦ ?_⟩
  apply (measure (fun v : Fin 30 ↦ v.val)).wf.induction v
  intro v ih
  by_cases hv : v = 0
  · rw [hv]
  · obtain ⟨hadj, hlt⟩ := parent30_correct v hv
    exact (ih (parent30 v) hlt).trans hadj.symm.reachable

private def pathBlock30 (x : Fin 30) : Fin 10 :=
  ⟨x.val / 3, by have := x.isLt; omega⟩

private def pathCap30 (i : Fin 10) : ℕ := if i.val = 9 then 3 else 2

private theorem pathBlock30_last_count :
    ((Finset.univ : Finset (Fin 30)).filter (fun x ↦ pathBlock30 x = 9)).card = 3 := by decide +kernel

private theorem pathBlock30_adj {i : Fin 10} (hi : i.val ≠ 9) {x y : Fin 30}
    (hx : pathBlock30 x = i) (hy : pathBlock30 y = i) (hne : x ≠ y) : witness30.Adj x y := by
  have hx' := congrArg Fin.val hx
  have hy' := congrArg Fin.val hy
  change x.val / 3 = i.val at hx'
  change y.val / 3 = i.val at hy'
  have hi_lt := i.isLt
  have hx_lt : x.val < 27 := by omega
  have hy_lt : y.val < 27 := by omega
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact Or.inl ⟨hxy, Or.inl ⟨hy_lt, hx'.trans hy'.symm⟩⟩
  · exact Or.inr ⟨hyx, Or.inl ⟨hx_lt, hy'.trans hx'.symm⟩⟩

private theorem pathBlock30_forest_bound (F : Finset (Fin 30))
    (hF : (witness30.induce (F : Set (Fin 30))).IsAcyclic) (i : Fin 10) :
    (F.filter (fun x ↦ pathBlock30 x = i)).card ≤ pathCap30 i := by
  let B := F.filter (fun x ↦ pathBlock30 x = i)
  by_cases hi : i.val = 9
  · have hi' : i = 9 := Fin.ext hi
    subst i
    have hc := Finset.card_le_card (Finset.filter_subset_filter (fun x ↦ pathBlock30 x = 9)
      (Finset.subset_univ F))
    rw [pathBlock30_last_count] at hc
    exact hc
  · rw [pathCap30, if_neg hi]
    by_contra! hToo
    change 2 < B.card at hToo
    obtain ⟨T, hTB, hT⟩ := Finset.exists_subset_card_eq (show 3 ≤ B.card by omega)
    have hTF : T ⊆ F := hTB.trans (Finset.filter_subset _ _)
    let e : (↑T : Type) ↪ (F : Set (Fin 30)) :=
      ⟨fun x ↦ ⟨x.val, hTF x.property⟩, fun _ _ he ↦ Subtype.ext
        (congrArg (fun z : (F : Set (Fin 30)) ↦ z.val) he)⟩
    apply hF.cliqueFree (by decide : 3 ≤ 3) (T.attach.map e)
    rw [SimpleGraph.isNClique_induce_iff, Finset.map_map]
    change witness30.IsNClique 3 (T.attach.map (Function.Embedding.subtype _))
    rw [Finset.attach_map_val]
    refine ⟨?_, hT⟩
    intro x hx y hy hne
    exact pathBlock30_adj hi (Finset.mem_filter.mp (hTB hx)).2 (Finset.mem_filter.mp (hTB hy)).2 hne

/-- An induced forest takes at most two vertices from each triangle and at most
three additional vertices from the leaf block. -/
theorem witness30_forest_upper (F : Finset (Fin 30))
    (hF : (witness30.induce (F : Set (Fin 30))).IsAcyclic) : F.card ≤ 21 := by
  have hSum : F.card = ∑ i : Fin 10, (F.filter (fun x ↦ pathBlock30 x = i)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ ↦ Finset.mem_univ (pathBlock30 x))
  rw [hSum]
  calc
    _ ≤ ∑ i : Fin 10, pathCap30 i := Finset.sum_le_sum fun i _ ↦ pathBlock30_forest_bound F hF i
    _ = 21 := by decide +kernel

private def witness30Forest : Finset (Fin 30) :=
  Finset.univ.filter fun v ↦ 27 ≤ v.val ∨ v.val % 3 ≠ 0

private def witness30ForestGraph :=
  witness30.induce (witness30Forest : Set (Fin 30))

/-- Keeping the two non-ports of each triangle and the three leaves attains 21. -/
theorem witness30_forest_attains :
    ∃ F : Finset (Fin 30), (witness30.induce (F : Set (Fin 30))).IsAcyclic ∧ F.card = 21 := by
  refine ⟨witness30Forest, ?_, by decide +kernel⟩
  change witness30ForestGraph.IsAcyclic
  intro x p hp
  have keep (v : (witness30Forest : Set (Fin 30))) :
      27 ≤ v.val.val ∨ v.val.val % 3 ≠ 0 := (Finset.mem_filter.mp v.property).2
  have unique : (witness30ForestGraph.neighborSet x).Subsingleton := by
    intro y hy z hz
    change witness30.Adj x.val y.val at hy
    change witness30.Adj x.val z.val at hz
    have hxy : x.val.val ≠ y.val.val := fun h ↦ hy.ne (Fin.ext h)
    have hxz : x.val.val ≠ z.val.val := fun h ↦ hz.ne (Fin.ext h)
    change pathForward30 x.val y.val ∨ pathForward30 y.val x.val at hy
    change pathForward30 x.val z.val ∨ pathForward30 z.val x.val at hz
    simp only [pathForward30, Fin.lt_def] at hy hz
    have hx := keep x
    have hy' := keep y
    have hz' := keep z
    apply Subtype.ext
    apply Fin.ext
    omega
  have hTwo := hp.ncard_neighborSet_toSubgraph_eq_two p.start_mem_support
  have hLe := Set.ncard_le_ncard (p.toSubgraph.neighborSet_subset x)
  change _ ≤ (witness30ForestGraph.neighborSet x).ncard at hLe
  have hOne := Set.ncard_le_one_iff_subsingleton.mpr unique
  omega

private def degreeCode30 (x : Fin 30) : ℕ :=
  if 27 ≤ x.val then 1
  else if x.val % 3 ≠ 0 then 2
  else if x.val = 12 then 5
  else 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness30_degree_table :
    ∀ x : Fin 30, witness30.degree x = degreeCode30 x := by decide +kernel

private theorem witness30_degree_values (x : Fin 30) :
    witness30.degree x = 1 ∨ witness30.degree x = 2 ∨
      witness30.degree x = 4 ∨ witness30.degree x = 5 := by
  rw [witness30_degree_table]
  unfold degreeCode30
  split_ifs <;> simp

private def frequencyCode30 (d : ℕ) : ℕ :=
  (Finset.univ.filter fun x ↦ degreeCode30 x = d).card

private theorem witness30_frequency_eq_code (d : ℕ) :
    frequency witness30 d = frequencyCode30 d := by
  unfold frequency frequencyCode30
  simp only [witness30_degree_table]

theorem witness30_frequencies :
    frequency witness30 1 = 3 ∧ frequency witness30 2 = 18 ∧
      frequency witness30 4 = 8 ∧ frequency witness30 5 = 1 := by
  simp only [witness30_frequency_eq_code]
  decide +kernel

private theorem witness30_degree_sum :
    (∑ x : Fin 30, witness30.degree x) = 76 := by
  simp only [witness30_degree_table]
  decide +kernel

theorem witness30_edge_count : Nat.card witness30.edgeSet = 38 := by
  have h := witness30.sum_degrees_eq_twice_card_edges
  rw [witness30_degree_sum, witness30.edgeFinset_card, ← Nat.card_eq_fintype_card] at h
  omega

/-- The three leaves win the even-complement-degree mode. -/
theorem witness30_even_mode : WinsEvenMode witness30 1 := by
  obtain ⟨h1, _, _, h5⟩ := witness30_frequencies
  refine ⟨by rw [h1]; decide, by rw [Fintype.card_fin]; decide, ?_⟩
  intro k hk hEven
  rw [Fintype.card_fin] at hEven
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hk
  have hDegree := (Finset.mem_filter.mp hx).2
  rcases witness30_degree_values x with h | h | h | h
  · have hk' : k = 1 := hDegree.symm.trans h
    rw [hk']
    exact ⟨le_rfl, fun _ ↦ le_rfl⟩
  · have hk' : k = 2 := hDegree.symm.trans h
    exact (by decide : ¬Even (30 - 1 - 2 : ℕ)) (hk' ▸ hEven) |>.elim
  · have hk' : k = 4 := hDegree.symm.trans h
    exact (by decide : ¬Even (30 - 1 - 4 : ℕ)) (hk' ▸ hEven) |>.elim
  · have hk' : k = 5 := hDegree.symm.trans h
    rw [hk', h1, h5]
    exact ⟨by decide, fun h ↦ (by decide : ¬(1 : ℕ) = 3) h |>.elim⟩

/-- The first floor reading gives 22 on this graph. -/
theorem witness30_floor_rhs :
    floorRhs (Fintype.card (Fin 30)) (Nat.card witness30.edgeSet) 1 = 22 := by
  rw [Fintype.card_fin, witness30_edge_count]
  decide

/-- The order-30 graph refutes the floor reading where the mode is taken
among the even complement degrees. -/
theorem witness30_violates_even_floor (F : Finset (Fin 30))
    (hF : (witness30.induce (F : Set (Fin 30))).IsAcyclic) :
    F.card < floorRhs (Fintype.card (Fin 30)) (Nat.card witness30.edgeSet) 1 := by
  rw [witness30_floor_rhs]
  exact (witness30_forest_upper F hF).trans_lt (by decide)

#print axioms witness30_connected
#print axioms witness30_forest_upper
#print axioms witness30_forest_attains
#print axioms witness30_edge_count
#print axioms witness30_even_mode
#print axioms witness30_floor_rhs
#print axioms witness30_violates_even_floor

end Graffiti66
