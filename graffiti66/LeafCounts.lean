import CycleDeletion
import DegreeModes

namespace Graffiti66

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem neighbor_not_leaf (h : G.Preconnected) {a v w : V} (ha : 2 ≤ G.degree a)
    (hv : G.degree v = 1) (hvw : G.Adj v w) : 2 ≤ G.degree w := by
  by_contra! hlow
  have hw : G.degree w = 1 := by have := hvw.degree_pos_right; omega
  have hva : v ≠ a := fun e ↦ by subst a; omega
  have hwa : w ≠ a := fun e ↦ by subst a; omega
  obtain ⟨p, hp⟩ := h.exists_isPath v a
  have hnil := SimpleGraph.Walk.not_nil_of_ne (p := p) hva
  obtain ⟨z, _, hz⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  have hsecond : p.snd = w := (hz _ (p.adj_snd hnil)).trans (hz _ hvw).symm
  have hmem : w ∈ p.support := by
    rw [← hsecond]
    exact p.snd_mem_support_of_mem_edges (p.mk_start_snd_mem_edges hnil)
  obtain ⟨y, _, hy⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hw
  have hsingle : (G.neighborSet w).Subsingleton :=
    fun u hu u' hu' ↦ (hy u hu).trans (hy u' hu').symm
  exact hp.isTrail.not_mem_support_of_subsingleton_neighborSet hvw.ne.symm hwa hsingle hmem

private noncomputable def interiorEdgesEquiv (S : Set V) :
    (G.induce S).edgeSet ≃ {e : G.edgeSet // ∀ v ∈ e.val, v ∈ S} := by
  let embed : S ↪ V := Function.Embedding.subtype _
  let f (e : (G.induce S).edgeSet) : {e : G.edgeSet // ∀ v ∈ e.val, v ∈ S} := by
    refine ⟨⟨embed.sym2Map e.val, ?_⟩, ?_⟩
    · obtain ⟨e, he⟩ := e
      induction e using Sym2.ind
      exact he
    · obtain ⟨e, _⟩ := e
      induction e using Sym2.ind with
      | _ x y =>
        intro v hv
        change v ∈ s(x.val, y.val) at hv
        rcases Sym2.mem_iff.mp hv with e | e
        · exact e.symm ▸ x.property
        · exact e.symm ▸ y.property
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    exact Subtype.ext (embed.sym2Map.injective (congrArg (fun e ↦ e.val.val) he))
  · rintro ⟨⟨e, he⟩, hi⟩
    induction e using Sym2.ind with
    | _ v w =>
      let x : S := ⟨v, hi _ (Sym2.mem_iff.mpr (Or.inl rfl))⟩
      let y : S := ⟨w, hi _ (Sym2.mem_iff.mpr (Or.inr rfl))⟩
      exact ⟨⟨s(x, y), he⟩, rfl⟩

/-- Deleting all original leaves in a connected graph with a cycle removes one
    vertex and one edge per leaf. -/
theorem leafPeel_counts (h : G.Connected) {a : V} (p : G.Walk a a) (hp : p.IsCycle) :
    let S : Set V := {v | 2 ≤ G.degree v}
    Nat.card S + frequency G 1 = Fintype.card V ∧
      Nat.card (G.induce S).edgeSet + frequency G 1 = Nat.card G.edgeSet := by
  classical
  let S : Set V := {v | 2 ≤ G.degree v}
  let Leaves : Set V := {v | G.degree v = 1}
  obtain ⟨b, hb⟩ := (connected_induce_nonleaves_of_cycle G h p hp).nonempty
  haveI : Nontrivial V := SimpleGraph.nontrivial_of_degree_ne_zero (G := G) (v := b)
    (by change 2 ≤ G.degree b at hb; omega)
  have hpos (v : V) := h.preconnected.degree_pos_of_nontrivial v
  have hcompl : Sᶜ = Leaves := by
    ext v
    change (¬ 2 ≤ G.degree v) ↔ G.degree v = 1
    have := hpos v
    omega
  have hfreq : Nat.card Leaves = frequency G 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  constructor
  · have hn := Nat.card_congr (Equiv.Set.sumCompl S)
    rw [Nat.card_sum, hcompl, hfreq, Nat.card_eq_fintype_card (α := V)] at hn
    exact hn
  · let Inside : Set G.edgeSet := {e | ∀ v ∈ e.val, v ∈ S}
    have leafNeighbor (v : Leaves) : ∃! w, G.Adj v.val w :=
      SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp v.property
    let neighbor (v : Leaves) := (leafNeighbor v).choose
    have adj (v : Leaves) : G.Adj v.val (neighbor v) := (leafNeighbor v).choose_spec.1
    have adjEq (v : Leaves) (w : V) (hw : G.Adj v.val w) : w = neighbor v :=
      (leafNeighbor v).choose_spec.2 w hw
    have neighborS (v : Leaves) : neighbor v ∈ S :=
      neighbor_not_leaf G h.preconnected hb v.property (adj v)
    have leafOutside (v : Leaves) : v.val ∉ S := by
      change v.val ∈ Sᶜ
      rw [hcompl]
      exact v.property
    let edge (v : Leaves) : (Insideᶜ : Set G.edgeSet) :=
      ⟨⟨s(v.val, neighbor v), adj v⟩, fun hv ↦
        leafOutside v (hv v.val (Sym2.mem_iff.mpr (Or.inl rfl)))⟩
    have edgeInj : Function.Injective edge := by
      intro v w he
      have he' : s(v.val, neighbor v) = s(w.val, neighbor w) :=
        congrArg (fun e ↦ e.val.val) he
      rcases Sym2.eq_iff.mp he' with hsame | hswap
      · exact Subtype.ext hsame.1
      · have hv : v.val ∈ S := hswap.1.symm ▸ neighborS w
        have hleaf := v.property
        change 2 ≤ G.degree v.val at hv
        change G.degree v.val = 1 at hleaf
        omega
    have edgeSurj : Function.Surjective edge := by
      rintro ⟨⟨e, he⟩, hout⟩
      have hout' : ¬ ∀ v ∈ e, v ∈ S := hout
      push Not at hout'
      obtain ⟨v, hv, hvs⟩ := hout'
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
      have hvleaf : v ∈ Leaves := hcompl ▸ hvs
      let leaf : Leaves := ⟨v, hvleaf⟩
      have hadj : G.Adj leaf.val w := he
      refine ⟨leaf, Subtype.ext (Subtype.ext ?_)⟩
      change s(leaf.val, neighbor leaf) = s(leaf.val, w)
      rw [← adjEq leaf w hadj]
    have hm := Nat.card_congr (Equiv.Set.sumCompl Inside)
    have hinterior : Nat.card (G.induce S).edgeSet = Nat.card Inside :=
      Nat.card_congr (interiorEdgesEquiv G S)
    rw [Nat.card_sum, ← hinterior,
      ← Nat.card_congr (Equiv.ofBijective edge ⟨edgeInj, edgeSurj⟩), hfreq] at hm
    exact hm

#print axioms leafPeel_counts

end Graffiti66
