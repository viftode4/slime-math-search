import DegreeModes
import Thresholds
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace Graffiti66
open scoped BigOperators

private def forward10 (x y : Fin 10) : Prop :=
  x < y ∧ ((y.val < 3) ∨ (3 ≤ x.val ∧ y.val < 7) ∨
    (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 7) ∨ (x = 4 ∧ y = 8) ∨ (x = 5 ∧ y = 9))

/-- Bhattacharjee's order-ten witness, with the triangle first, then the four-clique and leaves. -/
def witness10 : SimpleGraph (Fin 10) where
  Adj x y := forward10 x y ∨ forward10 y x
  symm.symm _ _ h := h.symm
  loopless.irrefl x h := h.elim (fun h ↦ (lt_irrefl x) h.1) (fun h ↦ (lt_irrefl x) h.1)

instance : DecidableRel witness10.Adj := by
  intro x y
  change Decidable (forward10 x y ∨ forward10 y x)
  unfold forward10
  infer_instance

private def parent10 (x : Fin 10) : Fin 10 := if x = 7 then 3 else if x = 8 then 4 else
  if x = 9 then 5 else if 4 ≤ x.val then 3 else 0

private theorem parent10_ok : ∀ x : Fin 10, x ≠ 0 →
    witness10.Adj x (parent10 x) ∧ (parent10 x).val < x.val := by decide +kernel

theorem witness10_connected : witness10.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable witness10).mpr
  refine ⟨0, fun v ↦ ?_⟩
  apply (measure (fun v : Fin 10 ↦ v.val)).wf.induction v
  intro v ih
  by_cases hv : v = 0
  · rw [hv]
  · obtain ⟨hadj, hlt⟩ := parent10_ok v hv
    exact (ih (parent10 v) hlt).trans hadj.symm.reachable

private def block10 (x : Fin 10) : Fin 3 := if x.val < 3 then 0 else if x.val < 7 then 1 else 2
private def cap10 (i : Fin 3) : ℕ := if i = 2 then 3 else 2

private theorem topBlock10_card : ((Finset.univ : Finset (Fin 10)).filter
    (fun x ↦ block10 x = 2)).card = 3 := by decide +kernel

private theorem block10_adj : ∀ (x y : Fin 10), x ≠ y → block10 x = block10 y →
    block10 x ≠ 2 → witness10.Adj x y := by decide +kernel

theorem witness10_forest_upper (F : Finset (Fin 10))
    (hF : (witness10.induce (F : Set (Fin 10))).IsAcyclic) : F.card ≤ 7 := by
  have hB (i : Fin 3) : (F.filter (fun x ↦ block10 x = i)).card ≤ cap10 i := by
    let B := F.filter (fun x ↦ block10 x = i)
    by_cases hi : i = 2
    · subst i
      have hc := Finset.card_le_card (Finset.filter_subset_filter (fun x ↦ block10 x = 2)
        (Finset.subset_univ F))
      simpa [cap10, topBlock10_card] using hc
    · rw [cap10, if_neg hi]
      by_contra! hToo
      change 2 < B.card at hToo
      obtain ⟨T, hTB, hT⟩ := Finset.exists_subset_card_eq (show 3 ≤ B.card by omega)
      have hTF : T ⊆ F := hTB.trans (Finset.filter_subset _ _)
      let e : (↑T : Type) ↪ (F : Set (Fin 10)) :=
        ⟨fun x ↦ ⟨x.val, hTF x.property⟩,
          fun _ _ he ↦ Subtype.ext (congrArg (fun z : (F : Set (Fin 10)) ↦ z.val) he)⟩
      apply hF.cliqueFree (by decide : 3 ≤ 3) (T.attach.map e)
      rw [SimpleGraph.isNClique_induce_iff, Finset.map_map]
      change witness10.IsNClique 3 (T.attach.map (Function.Embedding.subtype _))
      rw [Finset.attach_map_val]
      refine ⟨?_, hT⟩
      intro x hx y hy hne
      have hxi := (Finset.mem_filter.mp (hTB hx)).2
      have hyi := (Finset.mem_filter.mp (hTB hy)).2
      exact block10_adj x y hne (hxi.trans hyi.symm) (hxi ▸ hi)
  rw [Finset.card_eq_sum_card_fiberwise (fun x _ ↦ Finset.mem_univ (block10 x))]
  calc
    _ ≤ ∑ i : Fin 3, cap10 i := Finset.sum_le_sum fun i _ ↦ hB i
    _ = 7 := by decide +kernel

private theorem witness10_degree_sum : (∑ x : Fin 10, witness10.degree x) = 26 := by decide +kernel

theorem witness10_edges : Nat.card witness10.edgeSet = 13 := by
  have h := witness10.sum_degrees_eq_twice_card_edges
  rw [witness10_degree_sum, witness10.edgeFinset_card, ← Nat.card_eq_fintype_card] at h
  omega

private theorem witness10_frequencies : ∀ k : Fin 10, k.val ≠ 1 →
    frequency witness10 k.val < frequency witness10 1 := by decide +kernel

private theorem witness10_frequent_one : frequency witness10 1 = 3 := by decide +kernel

theorem witness10_unique_mode (k : ℕ) (hk : k ≠ 1) : frequency witness10 k < frequency witness10 1 := by
  by_cases h : k < 10
  · exact witness10_frequencies ⟨k, h⟩ hk
  · have hz : frequency witness10 k = 0 := by
      unfold frequency
      rw [Finset.card_filter_eq_zero_iff]
      intro x _ he
      have hdeg := witness10.degree_lt_card_verts x
      rw [Fintype.card_fin, he] at hdeg
      exact h hdeg
    rw [hz, witness10_frequent_one]
    decide

theorem witness10_even_mode : WinsEvenMode witness10 1 := by
  refine ⟨by rw [witness10_frequent_one]; decide, by rw [Fintype.card_fin]; decide, ?_⟩
  intro k _ _
  by_cases hk : k = 1
  · simp [hk]
  · have h := witness10_unique_mode k hk
    exact ⟨h.le, fun he ↦ False.elim (h.ne he)⟩

theorem witness10_ceiling_rhs : ceilingRhs (Fintype.card (Fin 10)) (Nat.card witness10.edgeSet) 1 = 8 := by
  rw [Fintype.card_fin, witness10_edges]
  decide +kernel

#print axioms witness10_connected
#print axioms witness10_even_mode
#print axioms witness10_forest_upper
#print axioms witness10_ceiling_rhs

end Graffiti66
