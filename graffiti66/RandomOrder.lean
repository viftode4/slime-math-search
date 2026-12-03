import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm

namespace Graffiti66

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertices with at most one earlier neighbor in the order given by the labels. -/
def orderForest (label : V ↪ ℕ) : Finset V :=
  Finset.univ.filter fun v ↦
    (Finset.univ.filter fun w ↦ G.Adj v w ∧ label w < label v).card ≤ 1

/-- A cycle would give its last vertex two earlier neighbors. -/
theorem orderForest_isAcyclic (label : V ↪ ℕ) :
    (G.induce (orderForest G label : Set V)).IsAcyclic := by
  classical
  intro a p hp
  obtain ⟨v, hvs, hvmax⟩ :=
    Finset.exists_max_image p.support.toFinset (fun w ↦ label w.val)
      ⟨a, List.mem_toFinset.mpr p.start_mem_support⟩
  let Earlier := Finset.univ.filter fun w ↦ G.Adj v.val w ∧ label w < label v.val
  have hc := hp.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp hvs)
  rw [Set.ncard_eq_toFinset_card'] at hc
  have hcard : (p.toSubgraph.neighborSet v).toFinset.card ≤ Earlier.card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro w hw
    have adj : p.toSubgraph.Adj v w := (Set.mem_toFinset (s := p.toSubgraph.neighborSet v)).mp hw
    have hmem := SimpleGraph.Walk.mem_support_of_adj_toSubgraph adj.symm
    have hle := hvmax w (List.mem_toFinset.mpr hmem)
    have hne : label w.val ≠ label v.val := by
      intro heq
      have hwv := Subtype.ext (label.injective heq)
      exact (p.toSubgraph.adj_sub adj).ne hwv.symm
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, p.toSubgraph.adj_sub adj, lt_of_le_of_ne hle hne⟩
  have hgood : Earlier.card ≤ 1 := (Finset.mem_filter.mp v.property).2
  omega

/-- At most one element of the given set has a strictly smaller label. -/
def twoEarliest [DecidableEq V] (s : Finset V) (label : V ↪ ℕ) : Finset V :=
  s.filter fun v ↦ (s.filter fun w ↦ label w < label v).card ≤ 1

omit [Fintype V] in
theorem twoEarliest_card [DecidableEq V] (s : Finset V) (label : V ↪ ℕ)
    (hs : 2 ≤ s.card) : (twoEarliest s label).card = 2 := by
  obtain ⟨x, hx, hxMin⟩ := Finset.exists_min_image s label
    (Finset.card_pos.mp (by omega))
  obtain ⟨y, hy, hyMin⟩ := Finset.exists_min_image (s.erase x) label
    (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega))
  have hyx := (Finset.mem_erase.mp hy).1
  have hys := (Finset.mem_erase.mp hy).2
  have hlt : label x < label y :=
    lt_of_le_of_ne (hxMin y hys) (fun e ↦ hyx (label.injective e).symm)
  have heq : twoEarliest s label = {x, y} := by
    ext z
    constructor
    · intro hz
      have ⟨hzs, hzsmall⟩ := Finset.mem_filter.mp hz
      by_contra h
      have hzx : z ≠ x := fun e ↦ h (by simp [e])
      have hzy : z ≠ y := fun e ↦ h (by simp [e])
      have hyz : label y < label z :=
        lt_of_le_of_ne (hyMin z (Finset.mem_erase.mpr ⟨hzx, hzs⟩))
          (fun e ↦ hzy (label.injective e).symm)
      have hsub : {x, y} ⊆ s.filter (fun w ↦ label w < label z) := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Finset.mem_filter.mpr ⟨hx, hlt.trans hyz⟩
        · rw [Finset.mem_singleton] at hw
          exact hw.symm ▸ Finset.mem_filter.mpr ⟨hys, hyz⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hyx.symm] at hcard
      omega
    · intro hz
      rcases Finset.mem_insert.mp hz with hz | hz
      · subst z
        refine Finset.mem_filter.mpr ⟨hx, ?_⟩
        have hempty : s.filter (fun w ↦ label w < label x) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro w hw
          have ⟨hws, hlt⟩ := Finset.mem_filter.mp hw
          exact hlt.not_ge (hxMin w hws)
        rw [hempty]
        simp
      · rw [Finset.mem_singleton] at hz
        subst z
        refine Finset.mem_filter.mpr ⟨hys, ?_⟩
        have hsub : s.filter (fun w ↦ label w < label y) ⊆ {x} := by
          intro w hw
          have ⟨hws, hlt⟩ := Finset.mem_filter.mp hw
          rw [Finset.mem_singleton]
          by_contra hne
          exact hlt.not_ge (hyMin w (Finset.mem_erase.mpr ⟨hne, hws⟩))
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x)
  rw [heq, Finset.card_pair hyx.symm]

omit [Fintype V] in
private theorem swap_preserves_set [DecidableEq V] (s : Finset V) {u v : V}
    (hu : u ∈ s) (hv : v ∈ s) : s.map (Equiv.swap u v).toEmbedding = s := by
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
    change Equiv.swap u v a ∈ s
    by_cases h₁ : a = u
    · subst a
      simpa using hv
    by_cases h₂ : a = v
    · subst a
      simpa using hu
    simpa [Equiv.swap_apply_of_ne_of_ne h₁ h₂] using ha
  · rw [Finset.card_map]

omit [Fintype V] in
private theorem twoEarliest_swap [DecidableEq V] (s : Finset V) (label : V ↪ ℕ)
    {u v : V} (hu : u ∈ s) (hv : v ∈ s) :
    u ∈ twoEarliest s ((Equiv.swap u v).toEmbedding.trans label) ↔
      v ∈ twoEarliest s label := by
  let e := Equiv.swap u v
  have huv : e u = v := Equiv.swap_apply_left u v
  have hmap : s.map e.toEmbedding = s := swap_preserves_set s hu hv
  have hfilter :
      (s.filter fun w ↦ label (e w) < label v).map e.toEmbedding =
        s.filter fun w ↦ label w < label v := by
    calc
      _ = (s.map e.toEmbedding).filter (fun w ↦ label w < label v) :=
        Finset.filter_map.symm
      _ = _ := by rw [hmap]
  have hcard := congrArg Finset.card hfilter
  rw [Finset.card_map] at hcard
  simp only [twoEarliest, Finset.mem_filter, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, hu, hv, true_and]
  change ((s.filter fun w ↦ label (e w) < label (e u)).card ≤ 1) ↔ _
  rw [huv, hcard]

private def successfulOrders [DecidableEq V] (s : Finset V) (label : V ↪ ℕ) (u : V) :
    Finset (Equiv.Perm V) :=
  Finset.univ.filter fun p ↦ u ∈ twoEarliest s (p.toEmbedding.trans label)

private theorem successfulOrders_card_eq [DecidableEq V] (s : Finset V) (label : V ↪ ℕ)
    {u v : V} (hu : u ∈ s) (hv : v ∈ s) :
    (successfulOrders s label u).card = (successfulOrders s label v).card := by
  let relabel := Equiv.mulRight (Equiv.swap v u)
  have heq : (successfulOrders s label v).map relabel.toEmbedding =
      successfulOrders s label u := by
    rw [successfulOrders, Finset.map_filter]
    have huniv : (Finset.univ : Finset (Equiv.Perm V)).map relabel.toEmbedding = Finset.univ :=
      Finset.map_univ_equiv relabel
    rw [huniv]
    ext p
    simp only [successfulOrders, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    have hp : (relabel.symm p).toEmbedding.trans label =
        (Equiv.swap v u).toEmbedding.trans (p.toEmbedding.trans label) := by
      ext w
      simp [relabel, Equiv.Perm.mul_apply]
    rw [hp, twoEarliest_swap _ _ hv hu]
  simpa only [Finset.card_map] using (congrArg Finset.card heq).symm

open scoped BigOperators in
private theorem successfulOrders_count [DecidableEq V] (s : Finset V) (label : V ↪ ℕ)
    (hs : 2 ≤ s.card) (v : V) (hv : v ∈ s) :
    s.card * (successfulOrders s label v).card = 2 * Fintype.card (Equiv.Perm V) := by
  calc
    _ = ∑ u ∈ s, (successfulOrders s label v).card := by simp
    _ = ∑ u ∈ s, (successfulOrders s label u).card := by
      exact Finset.sum_congr rfl fun u hu ↦ successfulOrders_card_eq s label hv hu
    _ = ∑ p : Equiv.Perm V, (twoEarliest s (p.toEmbedding.trans label)).card := by
      simp only [successfulOrders, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext u
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Finset.mem_filter.mp h).1, h⟩⟩
      · simp
    _ = _ := by simp [twoEarliest_card _ _ hs, Nat.mul_comm]

private def closedNeighbors [DecidableEq V] (v : V) : Finset V :=
  insert v (G.neighborFinset v)

private theorem closedNeighbors_card [DecidableEq V] (v : V) :
    (closedNeighbors G v).card = G.degree v + 1 := by
  rw [closedNeighbors, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    SimpleGraph.card_neighborFinset_eq_degree]

private theorem mem_orderForest_iff [DecidableEq V] (label : V ↪ ℕ) (v : V) :
    v ∈ orderForest G label ↔ v ∈ twoEarliest (closedNeighbors G v) label := by
  have heq : (closedNeighbors G v).filter (fun w ↦ label w < label v) =
      Finset.univ.filter (fun w ↦ G.Adj v w ∧ label w < label v) := by
    ext w
    by_cases hw : w = v
    · simp [hw]
    · simp [closedNeighbors, hw]
  have hv : v ∈ closedNeighbors G v := by simp [closedNeighbors]
  simp only [orderForest, twoEarliest, Finset.mem_filter, Finset.mem_univ, hv, true_and, heq]

open scoped BigOperators in
private theorem sum_orderForest_cards [DecidableEq V] (label : V ↪ ℕ) :
    ∑ p : Equiv.Perm V, (orderForest G (p.toEmbedding.trans label)).card =
      ∑ v : V, (successfulOrders (closedNeighbors G v) label v).card := by
  calc
    _ = ∑ p : Equiv.Perm V, ∑ v : V,
        if v ∈ twoEarliest (closedNeighbors G v) (p.toEmbedding.trans label) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [← mem_orderForest_iff G, ← Finset.sum_filter]
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [successfulOrders, Finset.card_eq_sum_ones, Finset.sum_filter]

open scoped BigOperators in
/-- The order method gives an induced forest at least as large as the sum of
    the inclusion probabilities for the individual vertices. -/
theorem exists_orderForest_ge_sum [Nonempty V] (hpos : ∀ v, 0 < G.degree v) :
    ∃ F : Finset V, (G.induce (F : Set V)).IsAcyclic ∧
      (∑ v : V, (2 : ℚ) / (G.degree v + 1)) ≤ (F.card : ℚ) := by
  classical
  let label := (Fintype.equivFin V).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  let count (v : V) := (successfulOrders (closedNeighbors G v) label v).card
  let score (p : Equiv.Perm V) := (orderForest G (p.toEmbedding.trans label)).card
  let total := Fintype.card (Equiv.Perm V)
  have total_pos : (0 : ℚ) < total := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm V)
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm V)) score
    Finset.univ_nonempty
  have hpmax (q : Equiv.Perm V) : score q ≤ score p := hp q (Finset.mem_univ _)
  have prob (v : V) : (count v : ℚ) = (total : ℚ) * (2 / (G.degree v + 1)) := by
    have hc := successfulOrders_count (closedNeighbors G v) label
      (by rw [closedNeighbors_card]; have := hpos v; omega) v (by simp [closedNeighbors])
    rw [closedNeighbors_card] at hc
    change (G.degree v + 1) * count v = 2 * total at hc
    have hcq : ((G.degree v : ℚ) + 1) * count v = 2 * total := by exact_mod_cast hc
    have hdenom : (G.degree v : ℚ) + 1 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one).ne'
    rw [← mul_div_assoc, eq_div_iff hdenom]
    simpa only [mul_comm] using hcq
  have hsum : (∑ q : Equiv.Perm V, (score q : ℚ)) = ∑ v : V, (count v : ℚ) := by
    exact_mod_cast sum_orderForest_cards G label
  have havg : (total : ℚ) * (∑ v : V, (2 : ℚ) / (G.degree v + 1)) ≤ total * score p := by
    rw [Finset.mul_sum, ← Finset.sum_congr rfl (fun v _ ↦ prob v), ← hsum]
    calc
      _ ≤ ∑ _q : Equiv.Perm V, (score p : ℚ) :=
        Finset.sum_le_sum fun q _ ↦ by exact_mod_cast hpmax q
      _ = _ := by simp [total]
  exact ⟨orderForest G (p.toEmbedding.trans label), orderForest_isAcyclic G _, le_of_mul_le_mul_left havg total_pos⟩

open scoped BigOperators in
/-- The graph-order and edge-count form of the random-order bound. -/
theorem exists_orderForest_bound [Nonempty V] (hpos : ∀ v, 0 < G.degree v) :
    ∃ F : Finset V, (G.induce (F : Set V)).IsAcyclic ∧
      2 * (Fintype.card V)^2 ≤
        F.card * (Fintype.card V + 2 * Nat.card G.edgeSet) := by
  classical
  let n := Fintype.card V
  let m := Nat.card G.edgeSet
  have hm : m = G.edgeFinset.card := by
    change Nat.card G.edgeSet = G.edgeFinset.card
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset, Set.toFinset_card]
  have hs : (∑ v : V, ((G.degree v : ℚ) + 1)) = (n : ℚ) + 2 * (m : ℚ) := by
    have hd := G.sum_degrees_eq_twice_card_edges
    rw [← hm] at hd
    have hdq : (∑ v : V, (G.degree v : ℚ)) = 2 * (m : ℚ) := by exact_mod_cast hd
    simp [Finset.sum_add_distrib, hdq, n, add_comm]
  have hCS := Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset V) (fun _ ↦ (1 : ℚ))
    (g := fun v ↦ (G.degree v : ℚ) + 1) (fun _ _ ↦ add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  have hrecip : (n : ℚ)^2 / (n + 2 * m : ℚ) ≤
      ∑ v : V, (1 : ℚ) / (G.degree v + 1) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, one_pow, hs] using hCS
  obtain ⟨F, hF, bound⟩ := exists_orderForest_ge_sum G hpos
  have hmul := mul_le_mul_of_nonneg_left hrecip (by norm_num : (0 : ℚ) ≤ 2)
  rw [Finset.mul_sum] at hmul
  simp only [← mul_div_assoc, mul_one] at hmul
  have hdiv := hmul.trans bound
  have hn : (0 : ℚ) < n := by exact_mod_cast Fintype.card_pos (α := V)
  have hdenom : (0 : ℚ) < n + 2 * m :=
    add_pos_of_pos_of_nonneg hn (mul_nonneg (by decide) (Nat.cast_nonneg _))
  have result := (div_le_iff₀ hdenom).mp hdiv
  exact ⟨F, hF, by exact_mod_cast result⟩

#print axioms exists_orderForest_bound
#print axioms successfulOrders_count
#print axioms successfulOrders_card_eq
#print axioms orderForest_isAcyclic
#print axioms twoEarliest_card

end Graffiti66
