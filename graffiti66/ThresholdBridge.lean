import CycleDeletion
import RandomOrder
import Subcubic
import Thresholds

namespace Graffiti66

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every connected finite graph satisfies the sparse term of the arithmetic certificate. -/
theorem exists_induced_forest_ge_sparseBound (G : SimpleGraph V) (h : G.Connected) :
    ∃ F : Finset V, (G.induce (F : Set V)).IsAcyclic ∧
      sparseBound (Fintype.card V) (Nat.card G.edgeSet) ≤ F.card := by
  exact exists_large_induced_forest_of_connected G h

theorem ceilDiv_le_of_le_mul {a b k : ℕ} (h : a ≤ k*b) (hb : 0 < b) :
    ceilDiv a b ≤ k := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hb).mpr
  rw [Nat.succ_mul]
  omega

omit [DecidableEq V] in
theorem exists_induced_forest_ge_randomOrderBound [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.Connected) :
    ∃ F : Finset V, (G.induce (F : Set V)).IsAcyclic ∧
      let n := Fintype.card V
      let m := Nat.card G.edgeSet
      ceilDiv (2 * n * n) (n + 2 * m) ≤ F.card := by
  haveI : Nonempty V := h.nonempty
  obtain ⟨F, hF, bound⟩ :=
    exists_orderForest_bound G (fun v ↦ h.preconnected.degree_pos_of_nontrivial v)
  let n := Fintype.card V
  let m := Nat.card G.edgeSet
  change 2 * n^2 ≤ F.card * (n + 2*m) at bound
  rw [pow_two, ← Nat.mul_assoc] at bound
  have hn : 0 < n := Fintype.card_pos
  have hdenom : 0 < n + 2*m := by omega
  exact ⟨F, hF, ceilDiv_le_of_le_mul bound hdenom⟩

/-- Combine the proved sparse and random-order bounds with the Shi–Xu inequality. -/
theorem forestBound_le_of_shiXu [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.Connected) {f : ℕ}
    (hmax : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ f)
    (hshi : 8 * Fintype.card V - (2 * Nat.card G.edgeSet + 2) ≤ 9 * f) :
    forestBound (Fintype.card V) (Nat.card G.edgeSet) ≤ f := by
  obtain ⟨S, hS, hSparse⟩ := exists_induced_forest_ge_sparseBound G h
  obtain ⟨R, hR, hOrder⟩ := exists_induced_forest_ge_randomOrderBound G h
  exact max_le (hSparse.trans (hmax S hS))
    (max_le (hOrder.trans (hmax R hR)) (ceilDiv_le_of_le_mul (by omega) (by decide)))

/-- The additive induction invariant supplies the Shi–Xu term on connected graphs. -/
theorem forestBound_le_of_shiXuForest [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.Connected) {f : ℕ}
    (hmax : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ f)
    (hshi : HasShiXuForest G) : forestBound (Fintype.card V) (Nat.card G.edgeSet) ≤ f := by
  classical
  apply forestBound_le_of_shiXu G h hmax
  obtain ⟨S, hS, hsize⟩ := hshi
  let F : Finset V := S.toFinset
  have hcoe : (F : Set V) = S := Set.coe_toFinset S
  have hcard : Nat.card S = F.card := by
    rw [← hcoe, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hF := hmax F ((congrArg (fun U : Set V ↦ (G.induce U).IsAcyclic) hcoe).mpr hS)
  letI : Nonempty V := h.nonempty
  have hcc : Nat.card G.ConnectedComponent = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨h.preconnected.subsingleton_connectedComponent, inferInstance⟩
  rw [hcard, hcc, Nat.card_eq_fintype_card (α := V)] at hsize
  omega

omit [DecidableEq V] in
/-- The complete graph lower bound used in the arithmetic certificate. -/
theorem forestBound_le [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.Connected) {f : ℕ}
    (hmax : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ f) :
    forestBound (Fintype.card V) (Nat.card G.edgeSet) ≤ f := by
  classical
  exact forestBound_le_of_shiXuForest G h hmax (shiXu_finite_graph G)

omit [DecidableEq V] in
/-- Every connected finite graph in the order range indexes a certified pair. -/
theorem checkedPair_of_connected (G : SimpleGraph V) (h : G.Connected)
    {maximumOrder : ℕ} {globalMode : Bool} (hcheck : checkThrough maximumOrder globalMode = true)
    (hn : 2 ≤ Fintype.card V) (hmax : Fintype.card V ≤ maximumOrder) :
    excludesPair (Fintype.card V) (Nat.card G.edgeSet) globalMode = true := by
  classical
  have hm := h.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card (α := V)] at hm
  apply checkedPair hcheck hn hmax (by omega)
  rw [Nat.card_eq_fintype_card, ← G.edgeFinset_card, ← Nat.choose_two_right]
  exact G.card_edgeFinset_le_card_choose_two

#print axioms exists_induced_forest_ge_sparseBound
#print axioms exists_induced_forest_ge_randomOrderBound
#print axioms forestBound_le_of_shiXu
#print axioms forestBound_le_of_shiXuForest
#print axioms forestBound_le
#print axioms checkedPair_of_connected

end Graffiti66
