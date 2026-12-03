import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.IncMatrix
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The binary cycle space of a finite simple graph and its local deletion bound.
    All graphs on the same vertex type share one ambient edge-vector space. -/

namespace Graffiti66

open LinearMap Module

variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev EdgeVector (V : Type*) := Sym2 V → ZMod 2

/-- Edge vectors supported on the edge set of a graph. -/
def edgeVectors (G : SimpleGraph V) : Submodule (ZMod 2) (EdgeVector V) where
  carrier := {x | ∀ e ∉ G.edgeSet, x e = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy e he
    change x e + y e = 0
    rw [hx e he, hy e he, add_zero]
  smul_mem' := by
    intro a x hx e he
    change a * x e = 0
    rw [hx e he, mul_zero]

/-- At each vertex, the sum of the incident edge coefficients is zero. -/
noncomputable def cycleSpace (G : SimpleGraph V) : Submodule (ZMod 2) (EdgeVector V) :=
  edgeVectors G ⊓ (Matrix.mulVecLin ((⊤ : SimpleGraph V).incMatrix (ZMod 2))).ker

private theorem mem_cycleSpace_delete (G : SimpleGraph V) (v : V) (x : EdgeVector V) :
    x ∈ cycleSpace (G.deleteIncidenceSet v) ↔
      x ∈ cycleSpace G ∧ ∀ e ∈ G.incidenceSet v, x e = 0 := by
  change ((∀ e ∉ (G.deleteIncidenceSet v).edgeSet, x e = 0) ∧ _) ↔
    ((∀ e ∉ G.edgeSet, x e = 0) ∧ _) ∧ _
  rw [G.edgeSet_deleteIncidenceSet]
  simp only [Set.mem_sdiff]
  constructor
  · rintro ⟨support, parity⟩
    exact ⟨⟨fun e he ↦ support e (fun h ↦ he h.1), parity⟩,
      fun e he ↦ support e (fun h ↦ h.2 he)⟩
  · rintro ⟨⟨support, parity⟩, vanishes⟩
    refine ⟨fun e he ↦ ?_, parity⟩
    by_cases h : e ∈ G.edgeSet
    · exact vanishes e (by simpa [h] using he)
    · exact support e h

/-- Restrict a cycle-space vector to the edges incident to one vertex. -/
def incidentRestriction (G : SimpleGraph V) (v : V) :
    cycleSpace G →ₗ[ZMod 2] (G.incidenceSet v → ZMod 2) where
  toFun x e := x.val e.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Deletion realizes exactly the kernel of incident restriction.
    The deleted vertex remains as an isolated vertex in the graph on `V`. -/
noncomputable def deletionKernel (G : SimpleGraph V) (v : V) :
    cycleSpace (G.deleteIncidenceSet v) ≃ₗ[ZMod 2] (incidentRestriction G v).ker where
  toFun x := ⟨⟨x.val, ((mem_cycleSpace_delete G v x.val).mp x.property).1⟩, by
    ext e
    exact ((mem_cycleSpace_delete G v x.val).mp x.property).2 e.val e.property⟩
  invFun x := ⟨x.val.val, (mem_cycleSpace_delete G v x.val.val).mpr
    ⟨x.val.property, fun e he ↦ congrFun (LinearMap.mem_ker.mp x.property) ⟨e, he⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Two incident edge coordinates on which the vectors have opposite unit values force
    a drop of at least two in binary cycle-space dimension when the vertex is deleted. -/
theorem deletion_drop_two (G : SimpleGraph V) (v : V)
    (x y : cycleSpace G) (e f : G.incidenceSet v)
    (hxe : x.val e.val = 1) (hye : y.val e.val = 0)
    (hxf : x.val f.val = 0) (hyf : y.val f.val = 1) :
    finrank (ZMod 2) (cycleSpace (G.deleteIncidenceSet v)) + 2 ≤
      finrank (ZMod 2) (cycleSpace G) := by
  classical
  let restrict := incidentRestriction G v
  let readPair : restrict.range →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    ((LinearMap.proj e).prod (LinearMap.proj f)).comp restrict.range.subtype
  have surjective : Function.Surjective readPair := by
    intro w
    refine ⟨⟨restrict (w.1 • x + w.2 • y), ⟨_, rfl⟩⟩, ?_⟩
    change (w.1 * x.val e.val + w.2 * y.val e.val,
      w.1 * x.val f.val + w.2 * y.val f.val) = w
    simp [hxe, hye, hxf, hyf]
  have rankBound := LinearMap.finrank_le_finrank_of_surjective surjective
  rw [Module.finrank_prod, Module.finrank_self] at rankBound
  have rankNullity := restrict.finrank_range_add_finrank_ker
  have kernelRank := (deletionKernel G v).finrank_eq
  change finrank (ZMod 2) (cycleSpace (G.deleteIncidenceSet v)) =
    finrank (ZMod 2) restrict.ker at kernelRank
  omega

/-- The indicator vector of a closed trail has even incidence at every vertex. -/
noncomputable def closedTrailVector (G : SimpleGraph V) {a : V} (p : G.Walk a a)
    (hp : p.IsTrail) : cycleSpace G := by
  let indicator : EdgeVector V := fun e ↦ if e ∈ p.edges then 1 else 0
  refine ⟨indicator, ⟨?_, ?_⟩⟩
  · intro e he
    exact if_neg (fun h ↦ he (p.edges_subset_edgeSet h))
  · apply LinearMap.mem_ker.mpr
    funext v
    change (∑ e, (⊤ : SimpleGraph V).incMatrix (ZMod 2) v e * indicator e) = 0
    rw [← Finset.sum_subset (Finset.subset_univ hp.edgesFinset) (by
      intro e _ he
      simp [indicator, show e ∉ p.edges from he])]
    have hc : ∀ e ∈ hp.edgesFinset,
        (⊤ : SimpleGraph V).incMatrix (ZMod 2) v e * indicator e =
          if v ∈ e then 1 else 0 := by
      intro e he
      have hpe : e ∈ p.edges := he
      have heG : e ∈ G.edgeSet := p.edges_subset_edgeSet hpe
      have hnd : ¬e.IsDiag := G.not_isDiag_of_mem_edgeSet heG
      rw [SimpleGraph.incMatrix_apply']
      simp [indicator, hpe, SimpleGraph.incidenceSet, hnd]
    rw [Finset.sum_congr rfl hc]
    have hEven : Even (p.edges.countP fun e ↦ v ∈ e) :=
      (hp.even_countP_edges_iff v).mpr (fun h ↦ (h rfl).elim)
    calc
      (∑ e ∈ hp.edgesFinset, if v ∈ e then (1 : ZMod 2) else 0) =
          Nat.cast (R := ZMod 2) (∑ e ∈ hp.edgesFinset, if v ∈ e then 1 else 0) := by
        simp
      _ = 0 := by
        rw [Finset.sum_boole, ZMod.natCast_eq_zero_iff_even]
        rw [List.countP_eq_length_filter] at hEven
        exact hEven

/-- Two closed trails with mutually exclusive incident edges force a rank drop of two. -/
theorem deletion_drop_two_of_closedTrails (G : SimpleGraph V) (v : V)
    {a b : V} (p : G.Walk a a) (q : G.Walk b b) (hp : p.IsTrail) (hq : q.IsTrail)
    (e f : G.incidenceSet v) (hep : e.val ∈ p.edges) (heq : e.val ∉ q.edges)
    (hfp : f.val ∉ p.edges) (hfq : f.val ∈ q.edges) :
    finrank (ZMod 2) (cycleSpace (G.deleteIncidenceSet v)) + 2 ≤
      finrank (ZMod 2) (cycleSpace G) := by
  apply deletion_drop_two G v (closedTrailVector G p hp) (closedTrailVector G q hq) e f
  · exact if_pos hep
  · exact if_neg heq
  · exact if_neg hfp
  · exact if_pos hfq

/-- The incidence matrix with one column for each edge of `G`. -/
private def edgeIncidence (G : SimpleGraph V) : Matrix V G.edgeSet (ZMod 2) :=
  Matrix.of fun v e ↦ (⊤ : SimpleGraph V).incMatrix (ZMod 2) v e.val

private theorem incidenceTranspose_apply (G : SimpleGraph V) (x : V → ZMod 2)
    {u v : V} (h : G.Adj u v) :
    (edgeIncidence G).transpose.mulVecLin x ⟨s(u, v), h⟩ =
      x u + x v := by
  classical
  change (∑ w, (⊤ : SimpleGraph V).incMatrix (ZMod 2) w s(u, v) * x w) = x u + x v
  have entry (w : V) :
      (⊤ : SimpleGraph V).incMatrix (ZMod 2) w s(u, v) * x w =
        if w = u ∨ w = v then x w else 0 := by
    rw [SimpleGraph.incMatrix_apply']
    simp [SimpleGraph.incidenceSet, Sym2.mem_iff, h.ne]
  simp_rw [entry]
  rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V)) (by
    intro w _ hw
    exact if_neg (by simpa using hw))]
  rw [Finset.sum_pair h.ne]
  simp

private theorem mem_transposeKernel (G : SimpleGraph V) (x : V → ZMod 2) :
    x ∈ (edgeIncidence G).transpose.mulVecLin.ker ↔
      ∀ u v, G.Adj u v → x u = x v := by
  classical
  rw [LinearMap.mem_ker, funext_iff]
  have zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
    rw [add_eq_zero_iff_eq_neg, ZMod.neg_eq_self_mod_two]
  constructor
  · intro hx u v huv
    apply (zero_iff _ _).mp
    rw [← incidenceTranspose_apply G x huv]
    exact hx ⟨s(u, v), huv⟩
  · rintro hx ⟨e, he⟩
    revert he
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro he
      have huv : G.Adj u v := he
      rw [incidenceTranspose_apply G x huv]
      exact (zero_iff _ _).mpr (hx u v huv)

omit [Fintype V] [DecidableEq V] in
private theorem eq_along_walk (G : SimpleGraph V) (x : V → ZMod 2)
    (hx : ∀ u v, G.Adj u v → x u = x v) {u v : V} (p : G.Walk u v) :
    x u = x v := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hx _ _ hadj).trans ih

/-- The kernel of transposed edge incidence is the space of functions on components. -/
private noncomputable def componentEquiv (G : SimpleGraph V) :
    (G.ConnectedComponent → ZMod 2) ≃ₗ[ZMod 2] (edgeIncidence G).transpose.mulVecLin.ker where
  toFun f := ⟨fun v ↦ f (G.connectedComponentMk v),
    (mem_transposeKernel G _).mpr (fun _ _ h ↦ congrArg f (SimpleGraph.ConnectedComponent.sound h.reachable))⟩
  invFun x := SimpleGraph.ConnectedComponent.lift x.val fun _ _ p _ ↦
    eq_along_walk G x.val ((mem_transposeKernel G _).mp x.property) p
  left_inv f := by
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restricting supported vectors to the actual edge columns preserves the cycle space. -/
private noncomputable def edgeKernelEquiv (G : SimpleGraph V) [DecidableRel G.Adj] :
    cycleSpace G ≃ₗ[ZMod 2] (edgeIncidence G).mulVecLin.ker := by
  have parity (x : EdgeVector V) (hx : ∀ e ∉ G.edgeSet, x e = 0) (v : V) :
      (edgeIncidence G).mulVecLin (fun e ↦ x e.val) v =
        ((⊤ : SimpleGraph V).incMatrix (ZMod 2)).mulVecLin x v := by
    change (∑ e : G.edgeSet, (⊤ : SimpleGraph V).incMatrix (ZMod 2) v e.val * x e.val) =
      ∑ e, (⊤ : SimpleGraph V).incMatrix (ZMod 2) v e * x e
    calc
      _ = ∑ e ∈ G.edgeSet.toFinset, (⊤ : SimpleGraph V).incMatrix (ZMod 2) v e * x e :=
        Finset.sum_set_coe G.edgeSet
      _ = _ := Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ by
        rw [hx e (by simpa using he), mul_zero]
  let extend (x : G.edgeSet → ZMod 2) (e : Sym2 V) : ZMod 2 :=
    if h : e ∈ G.edgeSet then x ⟨e, h⟩ else 0
  have extend_on (x : G.edgeSet → ZMod 2) (e : G.edgeSet) : extend x e.val = x e :=
    dif_pos e.property
  have extend_off (x : G.edgeSet → ZMod 2) (e : Sym2 V) (he : e ∉ G.edgeSet) :
      extend x e = 0 := dif_neg he
  refine
    { toFun := fun x ↦ ⟨fun e ↦ x.val e.val, ?_⟩
      invFun := fun x ↦ ⟨extend x.val, ⟨extend_off x.val, ?_⟩⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  · apply LinearMap.mem_ker.mpr
    funext v
    rw [parity x.val x.property.1]
    exact congrFun (LinearMap.mem_ker.mp x.property.2) v
  · apply LinearMap.mem_ker.mpr
    funext v
    rw [← parity _ (extend_off x.val)]
    simp_rw [extend_on]
    exact congrFun (LinearMap.mem_ker.mp x.property) v
  · intro x
    apply Subtype.ext
    funext e
    by_cases h : e ∈ G.edgeSet
    · exact extend_on _ ⟨e, h⟩
    · exact (extend_off _ e h).trans (x.property.1 e h).symm
  · intro x
    apply Subtype.ext
    funext e
    exact extend_on _ e

/-- The binary cycle-space dimension is `m - n + c`, expressed without truncated subtraction. -/
theorem cycleSpace_finrank_add_vertices (G : SimpleGraph V) :
    finrank (ZMod 2) (cycleSpace G) + Fintype.card V =
      Nat.card G.edgeSet + Nat.card G.ConnectedComponent := by
  classical
  letI := Fintype.ofFinite G.ConnectedComponent
  have hEdge := (edgeKernelEquiv G).finrank_eq
  have hComp := (componentEquiv G).finrank_eq
  rw [Module.finrank_pi] at hComp
  have h₁ := (edgeIncidence G).mulVecLin.finrank_range_add_finrank_ker
  have h₂ := (edgeIncidence G).transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h₁ h₂
  change (edgeIncidence G).rank + _ = _ at h₁
  change (edgeIncidence G).transpose.rank + _ = _ at h₂
  rw [Matrix.rank_transpose] at h₂
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- The vertex has two incident edges, each used by only one of two closed trails. -/
def HasDivergingTrails (G : SimpleGraph V) (v : V) : Prop :=
  ∃ (a b : V) (p : G.Walk a a) (q : G.Walk b b) (e f : G.incidenceSet v),
    p.IsTrail ∧ q.IsTrail ∧
      e.val ∈ p.edges ∧ e.val ∉ q.edges ∧ f.val ∉ p.edges ∧ f.val ∈ q.edges

/-- Isolate the specified vertices, keeping the ambient vertex type fixed. -/
def isolateVertices (G : SimpleGraph V) (S : Finset V) : SimpleGraph V :=
  G.deleteEdges {e | ∃ v ∈ S, v ∈ e}

omit [Fintype V] [DecidableEq V] in
theorem isolateVertices_adj (G : SimpleGraph V) (S : Finset V) (u v : V) :
    (isolateVertices G S).Adj u v ↔ G.Adj u v ∧ u ∉ S ∧ v ∉ S := by
  simp [isolateVertices, SimpleGraph.deleteEdges_adj, Sym2.mem_iff]
  grind

omit [Fintype V] in
private theorem isolateVertices_insert (G : SimpleGraph V) (S : Finset V) (v : V) :
    isolateVertices G (insert v S) = isolateVertices (G.deleteIncidenceSet v) S := by
  ext u w
  simp only [isolateVertices_adj, Finset.mem_insert, not_or,
    SimpleGraph.deleteIncidenceSet_adj]
  tauto

omit [Fintype V] [DecidableEq V] in
private theorem hasNeighbor_of_hasDivergingTrails (G : SimpleGraph V) (v : V)
    (h : HasDivergingTrails G v) : ∃ w, G.Adj v w := by
  obtain ⟨_, _, _, _, e, _, _⟩ := h
  have he := e.property
  change e.val ∈ G.edgeSet ∧ v ∈ e.val at he
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he.2
  refine ⟨w, ?_⟩
  change s(v, w) ∈ G.edgeSet
  exact hw ▸ he.1

/-- Iterated rank-two deletions reach a graph with no further diverging closed trails.
    Each isolated vertex charged to the process was nonisolated in the original graph. -/
theorem exists_isolateVertices_terminal (G : SimpleGraph V) :
    ∃ S : Finset V,
      (∀ v ∈ S, ∃ w, G.Adj v w) ∧
      (∀ v, ¬ HasDivergingTrails (isolateVertices G S) v) ∧
      finrank (ZMod 2) (cycleSpace (isolateVertices G S)) + 2 * S.card ≤
        finrank (ZMod 2) (cycleSpace G) := by
  classical
  generalize hr : finrank (ZMod 2) (cycleSpace G) = rank
  induction rank using Nat.strong_induction_on generalizing G with
  | h rank ih =>
    by_cases h : ∃ v, HasDivergingTrails G v
    · obtain ⟨v, hv⟩ := h
      have hadj := hasNeighbor_of_hasDivergingTrails G v hv
      obtain ⟨a, b, p, q, e, f, hp, hq, hep, heq, hfp, hfq⟩ := hv
      have drop := deletion_drop_two_of_closedTrails G v p q hp hq e f hep heq hfp hfq
      have smaller : finrank (ZMod 2) (cycleSpace (G.deleteIncidenceSet v)) < rank := by
        omega
      obtain ⟨S, hS, hterminal, hbound⟩ :=
        ih _ smaller (G.deleteIncidenceSet v) rfl
      have hvS : v ∉ S := by
        intro hmem
        obtain ⟨w, hw⟩ := hS v hmem
        exact (SimpleGraph.deleteIncidenceSet_adj.mp hw).2.1 rfl
      refine ⟨insert v S, ?_, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hadj
        · obtain ⟨x, hx⟩ := hS w hw
          exact ⟨x, (SimpleGraph.deleteIncidenceSet_adj.mp hx).1⟩
      · rw [isolateVertices_insert]
        exact hterminal
      · rw [isolateVertices_insert, Finset.card_insert_of_notMem hvS]
        omega
    · have hEmpty : isolateVertices G ∅ = G := by
        ext u v
        simp [isolateVertices_adj]
      refine ⟨∅, by simp, ?_, ?_⟩
      · rw [hEmpty]
        exact fun v hv ↦ h ⟨v, hv⟩
      · rw [hEmpty, hr]
        simp

omit [DecidableEq V] in
private theorem terminal_cycles_agree_at (G : SimpleGraph V)
    (terminal : ∀ v, ¬HasDivergingTrails G v) {a b v : V}
    (p : G.Walk a a) (q : G.Walk b b) (hp : p.IsCycle) (hq : q.IsCycle)
    (hvp : v ∈ p.support) (hvq : v ∈ q.support) :
    p.toSubgraph.neighborSet v = q.toSubgraph.neighborSet v := by
  classical
  have hcardP := hp.ncard_neighborSet_toSubgraph_eq_two hvp
  have hcardQ := hq.ncard_neighborSet_toSubgraph_eq_two hvq
  by_contra hne
  have hpq : ¬p.toSubgraph.neighborSet v ⊆ q.toSubgraph.neighborSet v := by
    intro h
    exact hne (Set.eq_of_subset_of_ncard_le h (by omega))
  have hqp : ¬q.toSubgraph.neighborSet v ⊆ p.toSubgraph.neighborSet v := by
    intro h
    exact hne (Set.eq_of_subset_of_ncard_le h (by omega)).symm
  obtain ⟨x, hxp, hxq⟩ := Set.not_subset.mp hpq
  obtain ⟨y, hyq, hyp⟩ := Set.not_subset.mp hqp
  change p.toSubgraph.Adj v x at hxp
  change q.toSubgraph.Adj v x → False at hxq
  change q.toSubgraph.Adj v y at hyq
  change p.toSubgraph.Adj v y → False at hyp
  let e : G.incidenceSet v := ⟨s(v, x), ⟨p.toSubgraph.adj_sub hxp, by simp⟩⟩
  let f : G.incidenceSet v := ⟨s(v, y), ⟨q.toSubgraph.adj_sub hyq, by simp⟩⟩
  apply terminal v
  exact ⟨a, b, p, q, e, f, hp.isTrail, hq.isTrail,
    (p.adj_toSubgraph_iff_mem_edges).mp hxp, hxq ∘ (q.adj_toSubgraph_iff_mem_edges).mpr,
    hyp ∘ (p.adj_toSubgraph_iff_mem_edges).mpr, (q.adj_toSubgraph_iff_mem_edges).mp hyq⟩

omit [DecidableEq V] in
private theorem terminal_cycle_support_subset (G : SimpleGraph V)
    (terminal : ∀ v, ¬HasDivergingTrails G v) {a b v : V}
    (p : G.Walk a a) (q : G.Walk b b) (hp : p.IsCycle) (hq : q.IsCycle)
    (hvp : v ∈ p.support) (hvq : v ∈ q.support) :
    ∀ x ∈ p.support, x ∈ q.support := by
  intro x hxp
  have hreach := p.toSubgraph_connected ⟨v, p.mem_verts_toSubgraph.mpr hvp⟩
    ⟨x, p.mem_verts_toSubgraph.mpr hxp⟩
  obtain ⟨walk⟩ := hreach
  have propagate {u w : p.toSubgraph.verts} (r : p.toSubgraph.coe.Walk u w)
      (hu : u.val ∈ q.support) : w.val ∈ q.support := by
    induction r with
    | nil => exact hu
    | @cons u w x h _ ih =>
      apply ih
      have agree := terminal_cycles_agree_at G terminal p q hp hq
        (p.mem_verts_toSubgraph.mp u.property) hu
      have hqadj : q.toSubgraph.Adj u.val w.val :=
        (show w.val ∈ q.toSubgraph.neighborSet u.val from agree ▸ h)
      exact q.mem_verts_toSubgraph.mp (q.toSubgraph.edge_vert hqadj.symm)
  exact propagate walk hvq

omit [DecidableEq V] in
/-- At termination, simple cycles sharing a vertex have the same edge set. -/
theorem terminal_cycles_edges_eq_of_common_vertex (G : SimpleGraph V)
    (terminal : ∀ v, ¬HasDivergingTrails G v) {a b v : V}
    (p : G.Walk a a) (q : G.Walk b b) (hp : p.IsCycle) (hq : q.IsCycle)
    (hvp : v ∈ p.support) (hvq : v ∈ q.support) :
    p.edgeSet = q.edgeSet := by
  have hsub {a b : V} (p : G.Walk a a) (q : G.Walk b b) (hp : p.IsCycle) (hq : q.IsCycle)
      (hvp : v ∈ p.support) (hvq : v ∈ q.support) : p.edgeSet ⊆ q.edgeSet := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u w =>
      have hadj : p.toSubgraph.Adj u w :=
        (p.adj_toSubgraph_iff_mem_edges).mpr he
      have hu := p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hadj)
      have huq := terminal_cycle_support_subset G terminal p q hp hq hvp hvq u hu
      have agree := terminal_cycles_agree_at G terminal p q hp hq hu huq
      have hqadj : q.toSubgraph.Adj u w :=
        (show w ∈ q.toSubgraph.neighborSet u from agree ▸ hadj)
      exact (q.adj_toSubgraph_iff_mem_edges).mp hqadj
  exact Set.Subset.antisymm (hsub p q hp hq hvp hvq) (hsub q p hq hp hvq hvp)

/-- The nonzero support of a binary cycle-space vector is a spanning subgraph. -/
def vectorSupport (G : SimpleGraph V) (x : cycleSpace G) : SimpleGraph V :=
  G.deleteEdges {e | x.val e = 0}

/-- Every nonzero binary cycle-space vector contains a simple cycle in its support. -/
theorem vectorSupport_not_acyclic (G : SimpleGraph V) (x : cycleSpace G) (hx : x ≠ 0) :
    ¬(vectorSupport G x).IsAcyclic := by
  classical
  intro hacyclic
  let H := vectorSupport G x
  have adj (u v : V) : H.Adj u v ↔ G.Adj u v ∧ x.val s(u, v) ≠ 0 := by
    exact SimpleGraph.deleteEdges_adj
  obtain ⟨e, he⟩ : ∃ e, x.val e ≠ 0 := by
    by_contra! h
    exact hx (Subtype.ext (funext h))
  have edge : e ∈ G.edgeSet := by
    by_contra hn
    exact he (x.property.1 e hn)
  revert he edge
  induction e using Sym2.inductionOn with
  | _ u v =>
    intro he edge
    have huv := (adj u v).mpr ⟨edge, he⟩
    let C := H.connectedComponentMk u
    have huC : u ∈ C := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    have hvC : v ∈ C := (C.mem_supp_congr_adj huv).mp huC
    letI : Nontrivial C :=
      ⟨⟨⟨u, huC⟩, ⟨v, hvC⟩, fun h ↦ huv.ne (congrArg Subtype.val h)⟩⟩
    obtain ⟨w, hw⟩ := (hacyclic.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
    obtain ⟨z, hwz, hz⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hw
    have hwzH : H.Adj w.val z.val := (C.toSimpleGraph_adj w.property z.property).mp hwz
    have unique (y : V) (hwy : H.Adj w.val y) : y = z.val := by
      have hyC : y ∈ C := (C.mem_supp_congr_adj hwy).mp w.property
      exact congrArg Subtype.val (hz ⟨y, hyC⟩ ((C.toSimpleGraph_adj w.property hyC).mpr hwy))
    have parity := congrFun (LinearMap.mem_ker.mp x.property.2) w.val
    change (∑ e, (⊤ : SimpleGraph V).incMatrix (ZMod 2) w.val e * x.val e) = 0 at parity
    have term (e : Sym2 V) (hne : e ≠ s(w.val, z.val)) :
        (⊤ : SimpleGraph V).incMatrix (ZMod 2) w.val e * x.val e = 0 := by
      by_cases hwmem : w.val ∈ e
      · suffices hxzero : x.val e = 0 by rw [hxzero, mul_zero]
        by_contra hxne
        obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hwmem
        have hwyG : G.Adj w.val y := by
          by_contra hneg
          exact hxne (x.property.1 _ hneg)
        exact hne (by rw [unique y ((adj _ _).mpr ⟨hwyG, hxne⟩)])
      · rw [SimpleGraph.incMatrix_apply']
        simp [SimpleGraph.incidenceSet, hwmem]
    rw [Finset.sum_eq_single (s(w.val, z.val)) (fun e _ hne ↦ term e hne) (by simp)] at parity
    have hwzG := ((adj _ _).mp hwzH).1
    rw [SimpleGraph.incMatrix_apply'] at parity
    simp [SimpleGraph.incidenceSet, hwzG.ne] at parity
    exact ((adj _ _).mp hwzH).2 parity

/-- An acyclic graph has zero-dimensional binary cycle space. -/
theorem cycleSpace_finrank_eq_zero_of_acyclic (G : SimpleGraph V) (h : G.IsAcyclic) :
    finrank (ZMod 2) (cycleSpace G) = 0 := by
  apply finrank_zero_iff_forall_zero.mpr
  intro x
  by_contra hx
  exact vectorSupport_not_acyclic G x hx (h.anti (G.deleteEdges_le _))

/-- The generating vectors are the edge indicators of simple cycles. -/
def simpleCycleVectors (G : SimpleGraph V) : Set (cycleSpace G) :=
  {x | ∃ (a : V) (p : G.Walk a a) (hp : p.IsCycle),
    x = closedTrailVector G p hp.isTrail}

/-- Every binary cycle-space vector is a sum of simple cycle indicators. -/
theorem span_simpleCycleVectors (G : SimpleGraph V) :
    Submodule.span (ZMod 2) (simpleCycleVectors G) = ⊤ := by
  classical
  rw [Submodule.eq_top_iff']
  intro x
  let support (y : cycleSpace G) : Finset (Sym2 V) :=
    Finset.univ.filter (fun e ↦ y.val e ≠ 0)
  generalize hs : (support x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hx : x = 0
    · rw [hx]
      exact Submodule.zero_mem _
    · have hnot := vectorSupport_not_acyclic G x hx
      simp only [SimpleGraph.IsAcyclic, not_forall, Classical.not_not] at hnot
      obtain ⟨a, p, hp⟩ := hnot
      let q := p.mapLe (G.deleteEdges_le {e | x.val e = 0})
      have hq : q.IsCycle := hp.mapLe _
      let y := closedTrailVector G q hq.isTrail
      have hy : y ∈ Submodule.span (ZMod 2) (simpleCycleVectors G) :=
        Submodule.subset_span ⟨a, q, hq, rfl⟩
      have nonzero (e : Sym2 V) (he : e ∈ q.edges) : x.val e ≠ 0 := by
        have hEdges : q.edges = p.edges :=
          SimpleGraph.Walk.edges_mapLe_eq_edges (G.deleteEdges_le {e | x.val e = 0}) p
        rw [hEdges] at he
        have hmem : e ∈ p.edges := he
        have heSupport := p.edges_subset_edgeSet hmem
        exact ((G.edgeSet_deleteEdges {e | x.val e = 0}) ▸ heSupport).2
      have difference (e : Sym2 V) :
          (x - y).val e = x.val e - (if e ∈ q.edges then 1 else 0) := rfl
      have one_of_ne_zero : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
      have vanish (e : Sym2 V) (he : e ∈ q.edges) : (x - y).val e = 0 := by
        rw [difference, if_pos he, one_of_ne_zero _ (nonzero e he), sub_self]
      have hsubset : support (x - y) ⊆ support x := by
        intro e he
        simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        by_cases h : e ∈ q.edges
        · exact (he (vanish e h)).elim
        · simpa only [difference, if_neg h, sub_zero] using he
      let e := s(a, q.snd)
      have he : e ∈ q.edges := q.mk_start_snd_mem_edges hq.not_nil
      have hproper : support (x - y) ⊂ support x := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, ?_⟩
        intro hEq
        have hm : e ∈ support x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, nonzero e he⟩
        rw [← hEq] at hm
        exact (Finset.mem_filter.mp hm).2 (vanish e he)
      have small := Finset.card_lt_card hproper
      have hdiff := ih _ (hs ▸ small) (x - y) rfl
      simpa only [sub_add_cancel] using Submodule.add_mem _ hdiff hy

/-- The terminal graph needs at most one deletion per dimension of its cycle space,
    and each dimension accounts for at least three vertices in the cycle supports. -/
theorem terminal_forest_and_packing (G : SimpleGraph V)
    (terminal : ∀ v, ¬HasDivergingTrails G v) (B : Finset V)
    (hB : ∀ (a : V) (p : G.Walk a a), p.IsCycle → ∀ v ∈ p.support, v ∈ B) :
    ∃ T : Finset V, T ⊆ B ∧ T.card ≤ finrank (ZMod 2) (cycleSpace G) ∧
      (isolateVertices G T).IsAcyclic ∧ 3 * finrank (ZMod 2) (cycleSpace G) ≤ B.card := by
  classical
  let I := simpleCycleVectors G
  letI : Fintype I := Fintype.ofFinite I
  choose start walk cycle repr using fun i : I ↦ i.property
  have same {i j : I} (v : V) (hvi : v ∈ (walk i).support)
      (hvj : v ∈ (walk j).support) : i = j := by
    have eq := terminal_cycles_edges_eq_of_common_vertex G terminal (walk i) (walk j)
      (cycle i) (cycle j) hvi hvj
    apply Subtype.ext
    apply Subtype.ext
    funext e
    have he : e ∈ (walk i).edges ↔ e ∈ (walk j).edges := Set.ext_iff.mp eq e
    rw [repr i, repr j]
    change (if e ∈ (walk i).edges then (1 : ZMod 2) else 0) = if e ∈ (walk j).edges then 1 else 0
    simp only [he]
  have independent : LinearIndependent (ZMod 2) (fun i : I ↦ i.val) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    let e := s(start i, (walk i).snd)
    have hei : e ∈ (walk i).edges := (walk i).mk_start_snd_mem_edges (cycle i).not_nil
    let eval : cycleSpace G →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj e).comp (cycleSpace G).subtype
    have evaluated := congrArg eval hg
    rw [map_sum, map_zero] at evaluated
    have term (j : I) (hne : j ≠ i) : eval (g j • j.val) = 0 := by
      have hej : e ∉ (walk j).edges := by
        intro he
        have hmem : start i ∈ (walk j).support :=
          (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil (cycle j).not_nil).mpr
            ⟨e, he, by simp [e]⟩
        exact hne (same (start i) (by simp) hmem).symm
      change g j * j.val.val e = 0
      rw [repr j]
      change g j * (if e ∈ (walk j).edges then 1 else 0) = 0
      rw [if_neg hej, mul_zero]
    rw [Finset.sum_eq_single i (fun j _ hne ↦ term j hne) (by simp)] at evaluated
    change g i * i.val.val e = 0 at evaluated
    rw [repr i] at evaluated
    change g i * (if e ∈ (walk i).edges then 1 else 0) = 0 at evaluated
    simpa [hei] using evaluated
  have hcard : Fintype.card I = finrank (ZMod 2) (cycleSpace G) := by
    have hrange : Set.range (fun i : I ↦ i.val) = simpleCycleVectors G := Subtype.range_val
    have h := finrank_span_eq_card independent
    rwa [hrange, span_simpleCycleVectors, finrank_top, eq_comm] at h
  let vertices (i : I) := (walk i).support.tail.toFinset
  have supportSize (i : I) : 3 ≤ (vertices i).card := by
    change 3 ≤ (walk i).support.tail.toFinset.card
    rw [List.toFinset_card_of_nodup (cycle i).support_nodup,
      List.length_tail, (walk i).length_support, Nat.add_sub_cancel]
    exact (cycle i).three_le_length
  have hdisjoint : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint vertices := by
    intro i _ j _ hne
    refine Finset.disjoint_left.mpr fun v hvi hvj ↦ hne (same v ?_ ?_)
    · exact List.mem_of_mem_tail (List.mem_toFinset.mp hvi)
    · exact List.mem_of_mem_tail (List.mem_toFinset.mp hvj)
  have sizeBound : 3 * Fintype.card I ≤ B.card := calc
    _ = ∑ _i : I, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ i : I, (vertices i).card :=
      Finset.sum_le_sum (fun i _ ↦ supportSize i)
    _ = (Finset.univ.biUnion vertices).card := (Finset.card_biUnion hdisjoint).symm
    _ ≤ B.card := Finset.card_le_card fun v hv ↦ by
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
      exact hB _ (walk i) (cycle i) v (List.mem_of_mem_tail (List.mem_toFinset.mp hvi))
  let T := Finset.univ.image start
  refine ⟨T, ?_, ?_, ?_, hcard ▸ sizeBound⟩
  · intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hB _ (walk i) (cycle i) _ (by simp)
  · rw [← hcard]
    exact Finset.card_image_le
  · intro a p hp
    have hle : isolateVertices G T ≤ G := G.deleteEdges_le _
    let q := p.mapLe hle
    have hq : q.IsCycle := hp.mapLe hle
    let i : I := ⟨closedTrailVector G q hq.isTrail, ⟨a, q, hq, rfl⟩⟩
    have edgesEq : q.edgeSet = (walk i).edgeSet := by
      ext e
      have valueEq := congrArg (fun x : cycleSpace G ↦ x.val e) (repr i)
      change (if e ∈ q.edges then (1 : ZMod 2) else 0) =
        (if e ∈ (walk i).edges then 1 else 0) at valueEq
      by_cases h : e ∈ q.edges <;> by_cases k : e ∈ (walk i).edges <;> simp_all
    let e := s(start i, (walk i).snd)
    have he : e ∈ (walk i).edgeSet := (walk i).mk_start_snd_mem_edges (cycle i).not_nil
    have heq : e ∈ q.edgeSet := edgesEq.symm ▸ he
    have hep : e ∈ p.edges := (SimpleGraph.Walk.edges_mapLe_eq_edges hle p) ▸ heq
    have hadj : (isolateVertices G T).Adj (start i) (walk i).snd := p.edges_subset_edgeSet hep
    exact (isolateVertices_adj G T _ _).mp hadj |>.2.1
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- The deletion argument gives the sparse induced-forest inequality for every finite
    simple graph, with cycle-space dimension in place of the connected cycle rank. -/
theorem exists_large_induced_forest (G : SimpleGraph V) :
    ∃ F : Finset V, (G.induce (F : Set V)).IsAcyclic ∧
      F.card + finrank (ZMod 2) (cycleSpace G) ≥
        Fintype.card V +
          (3 * finrank (ZMod 2) (cycleSpace G) - Fintype.card V + 4) / 5 := by
  classical
  obtain ⟨S, _, hterminal, hdrop⟩ := exists_isolateVertices_terminal G
  let H := isolateVertices G S
  have within {a : V} (p : H.Walk a a) (hp : p.IsCycle) (v : V) (hv : v ∈ p.support) :
      v ∈ Sᶜ := by
    obtain ⟨e, he, hv'⟩ :=
      (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp hv
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv'
    have h : H.Adj v w := p.edges_subset_edgeSet he
    exact Finset.mem_compl.mpr ((isolateVertices_adj G S v w).mp h).2.1
  obtain ⟨T, _, hT, hforest, hpack⟩ :=
    terminal_forest_and_packing H hterminal Sᶜ (fun _ p hp ↦ within p hp)
  let F := (S ∪ T)ᶜ
  have hcombined : isolateVertices H T = isolateVertices G (S ∪ T) := by
    ext v w
    simp only [H, isolateVertices_adj, Finset.mem_union, not_or]
    tauto
  have hinduce : G.induce (F : Set V) = (isolateVertices G (S ∪ T)).induce (F : Set V) := by
    ext v w
    have hv : v.val ∉ S ∪ T := Finset.mem_compl.mp v.property
    have hw : w.val ∉ S ∪ T := Finset.mem_compl.mp w.property
    change G.Adj v.val w.val ↔ (isolateVertices G (S ∪ T)).Adj v.val w.val
    simp [isolateVertices_adj, hv, hw]
  refine ⟨F, ?_, ?_⟩
  · rw [hinduce, ← hcombined]
    exact hforest.induce _
  · have count : F.card + (S ∪ T).card = Fintype.card V :=
      Finset.card_compl_add_card _
    have unionBound : (S ∪ T).card ≤ S.card + T.card := Finset.card_union_le _ _
    rw [Finset.card_compl] at hpack
    change finrank (ZMod 2) (cycleSpace H) + 2 * S.card ≤
      finrank (ZMod 2) (cycleSpace G) at hdrop
    omega

/-- Equality in the basic cycle-rank bound forces the graph to be terminal. -/
theorem terminal_of_cycleRank_equality (G : SimpleGraph V)
    (hmax : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic →
      F.card + finrank (ZMod 2) (cycleSpace G) ≤ Fintype.card V) :
    ∀ v, ¬HasDivergingTrails G v := by
  classical
  intro v hv
  obtain ⟨a, b, p, q, e, f, hp, hq, hep, heq, hfp, hfq⟩ := hv
  have drop := deletion_drop_two_of_closedTrails G v p q hp hq e f hep heq hfp hfq
  let H := G.deleteIncidenceSet v
  obtain ⟨F, hF, hsize⟩ := exists_large_induced_forest H
  let E := F.erase v
  have hsub : (E : Set V) ⊆ (F : Set V) := by
    intro w hw
    exact (Finset.mem_erase.mp hw).2
  have hErase : (H.induce (E : Set V)).IsAcyclic := by
    exact hF.of_comap ⟨Set.inclusion hsub, Set.inclusion_injective hsub⟩
  have hNoMem : v ∉ (E : Set V) := Finset.notMem_erase v F
  have hAc : (G.induce (E : Set V)).IsAcyclic :=
    (G.induce_deleteIncidenceSet_of_notMem hNoMem) ▸ hErase
  have bound := hmax E hAc
  have hloss : F.card ≤ E.card + 1 := by
    by_cases h : v ∈ F
    · have hcard := Finset.card_erase_add_one h
      exact hcard.ge
    · exact le_trans (by rw [show E = F from Finset.erase_eq_of_notMem h]) (Nat.le_succ _)
  change finrank (ZMod 2) (cycleSpace H) + 2 ≤ finrank (ZMod 2) (cycleSpace G) at drop
  omega

omit [DecidableEq V] in
private theorem degree_ge_two_on_cycle (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : V} (p : G.Walk a a) (hp : p.IsCycle)
    {v : V} (hv : v ∈ p.support) : 2 ≤ G.degree v := by
  classical
  have hc := hp.ncard_neighborSet_toSubgraph_eq_two hv
  have hle := Set.ncard_le_ncard (p.toSubgraph.neighborSet_subset v)
  rw [hc, Set.ncard_eq_toFinset_card'] at hle
  rw [← G.card_neighborSet_eq_degree v, ← Set.toFinset_card]
  convert hle

omit [DecidableEq V] in
/-- Every original leaf can be added to an induced forest, all at once. -/
theorem induce_union_isAcyclic_of_degree_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Set V)
    (hS : (G.induce S).IsAcyclic) (hT : ∀ v ∈ T, G.degree v ≤ 1) :
    (G.induce (S ∪ T)).IsAcyclic := by
  intro a p hp
  let q := p.map (SimpleGraph.Embedding.induce (S ∪ T)).toHom
  have hq : q.IsCycle := hp.map Subtype.val_injective
  have contained : ∀ v ∈ q.support, v ∈ S := by
    intro v hv
    have hUnion : v ∈ S ∪ T := by
      change v ∈ (p.map (SimpleGraph.Embedding.induce (S ∪ T)).toHom).support at hv
      rw [SimpleGraph.Walk.support_map] at hv
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
      exact w.property
    rcases hUnion with h | h
    · exact h
    · have hlow := hT v h
      have hhigh := degree_ge_two_on_cycle G q hq hv
      omega
  have hq' : (q.induce S contained).IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective
      (f := (SimpleGraph.Embedding.induce S).toHom) Subtype.val_injective).mp
      (by rw [SimpleGraph.Walk.map_induce]; exact hq)
  exact hS _ hq'

omit [DecidableEq V] in
/-- The nonleaves of a connected graph containing a cycle induce a connected graph. -/
theorem connected_induce_nonleaves_of_cycle (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.Connected) {a : V} (p : G.Walk a a) (hp : p.IsCycle) :
    (G.induce {v | 2 ≤ G.degree v}).Connected := by
  classical
  refine { preconnected := ?_, nonempty := ?_ }
  · apply h.preconnected.induce_of_degree_eq_one
    intro v hv
    have hlow : G.degree v ≤ 1 := by
      change ¬2 ≤ G.degree v at hv
      omega
    rw [← Set.ncard_le_one_iff_subsingleton, Set.ncard_eq_toFinset_card']
    rw [← G.card_neighborSet_eq_degree v, ← Set.toFinset_card] at hlow
    convert hlow
  · exact ⟨⟨a, degree_ge_two_on_cycle G p hp p.start_mem_support⟩⟩

/-- At equality, at least three nonleaves are used per dimension of cycle space. -/
theorem nonleaves_ge_three_cycleRank_of_equality (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hmax : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic →
      F.card + finrank (ZMod 2) (cycleSpace G) ≤ Fintype.card V) :
    3 * finrank (ZMod 2) (cycleSpace G) ≤
      (Finset.univ.filter fun v ↦ 2 ≤ G.degree v).card := by
  classical
  let B := Finset.univ.filter fun v ↦ 2 ≤ G.degree v
  have hB (a : V) (p : G.Walk a a) (hp : p.IsCycle) (v : V) (hv : v ∈ p.support) :
      v ∈ B := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, degree_ge_two_on_cycle G p hp hv⟩
  obtain ⟨_, _, _, _, hcount⟩ := terminal_forest_and_packing G
    (terminal_of_cycleRank_equality G hmax) B hB
  exact hcount

/-- Cycle rank in the order and edge count coordinates of the finite certificate. -/
theorem cycleSpace_finrank_of_connected (G : SimpleGraph V) (h : G.Connected) :
    finrank (ZMod 2) (cycleSpace G) = Nat.card G.edgeSet + 1 - Fintype.card V := by
  haveI : Nonempty V := h.nonempty
  have hc : Nat.card G.ConnectedComponent = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨h.preconnected.subsingleton_connectedComponent, inferInstance⟩
  have hr := cycleSpace_finrank_add_vertices G
  rw [hc] at hr
  omega

/-- Connected form of the sparse bound, in the coordinates used by `sparseBound`. -/
theorem exists_large_induced_forest_of_connected (G : SimpleGraph V) (h : G.Connected) :
    ∃ F : Finset V, (G.induce (F : Set V)).IsAcyclic ∧
      let n := Fintype.card V
      let rank := Nat.card G.edgeSet + 1 - n
      n + (3 * rank - n + 4) / 5 - rank ≤ F.card := by
  obtain ⟨F, hF, bound⟩ := exists_large_induced_forest G
  rw [cycleSpace_finrank_of_connected G h] at bound
  exact ⟨F, hF, Nat.sub_le_of_le_add bound⟩

#print axioms exists_large_induced_forest_of_connected
#print axioms nonleaves_ge_three_cycleRank_of_equality
#print axioms induce_union_isAcyclic_of_degree_le_one
#print axioms connected_induce_nonleaves_of_cycle
#print axioms exists_large_induced_forest
#print axioms terminal_forest_and_packing
#print axioms span_simpleCycleVectors
#print axioms cycleSpace_finrank_eq_zero_of_acyclic
#print axioms terminal_cycles_edges_eq_of_common_vertex
#print axioms exists_isolateVertices_terminal
#print axioms cycleSpace_finrank_add_vertices
#print axioms deletion_drop_two_of_closedTrails

end Graffiti66
