import CeilingMinimum
import Witness10
import Witness30
import Witness37

namespace Graffiti66
open SimpleGraph

/-- `ceiling` selects the rounding rule. `globalMode` additionally requires
    a winning even degree to have maximum frequency across all degrees. -/
def Violates {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ceiling globalMode : Bool) : Prop :=
  ∃ d, WinsEvenMode G d ∧ (globalMode = true → ∀ k, frequency G k ≤ frequency G d) ∧
    ∀ F : Finset (Fin n), (G.induce (F : Set (Fin n))).IsAcyclic →
      F.card < (if ceiling then ceilingRhs n (Nat.card G.edgeSet) d
        else floorRhs n (Nat.card G.edgeSet) d)

/-- The order starts at two, where the average degree of a connected graph is positive. -/
def counterexampleOrders (ceiling globalMode : Bool) : Set ℕ :=
  {n | 2 ≤ n ∧ ∃ (G : SimpleGraph (Fin n)) (dec : DecidableRel G.Adj),
    G.Connected ∧ @Violates n G dec ceiling globalMode}

def simultaneousCounterexampleOrders : Set ℕ :=
  {n | 2 ≤ n ∧ ∃ (G : SimpleGraph (Fin n)) (dec : DecidableRel G.Adj),
    G.Connected ∧ ∀ ceiling globalMode, @Violates n G dec ceiling globalMode}

private theorem fin_nontrivial {n : ℕ} (h : 2 ≤ n) : Nontrivial (Fin n) := by
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [Fintype.card_fin]
  exact h

private theorem witness10_violates (globalMode : Bool) : Violates witness10 true globalMode := by
  refine ⟨1, witness10_even_mode, ?_, ?_⟩
  · intro _ k
    rcases eq_or_ne k 1 with rfl | hk
    · exact le_rfl
    · exact (witness10_unique_mode k hk).le
  · intro F hF
    have hb := witness10_ceiling_rhs
    rw [Fintype.card_fin] at hb
    change F.card < ceilingRhs 10 (Nat.card witness10.edgeSet) 1
    rw [hb]
    have := witness10_forest_upper F hF
    omega

private theorem witness30_violates : Violates witness30 false false := by
  refine ⟨1, witness30_even_mode, fun h ↦ False.elim (Bool.noConfusion h), ?_⟩
  intro F hF
  have hb : floorRhs 30 (Nat.card witness30.edgeSet) 1 = 22 := by
    rw [witness30_edge_count]
    decide +kernel
  simp only [Bool.false_eq_true, if_false, hb]
  have := witness30_forest_upper F hF
  omega

private theorem witness37_violates (ceiling globalMode : Bool) :
    Violates triangleStar37 ceiling globalMode := by
  refine ⟨2, triangleStar37_winsEvenMode, ?_, ?_⟩
  · intro _ k
    rcases eq_or_ne k 2 with rfl | hk
    · exact le_rfl
    · exact (triangleStar37_unique_mode k hk).le
  · intro F hF
    have hF' := triangleStar37_forest_card_le F hF
    have hFloor : floorRhs 37 (Nat.card triangleStar37.edgeSet) 2 = 26 := by
      rw [triangleStar37_edges]
      decide +kernel
    have hCeiling : ceilingRhs 37 (Nat.card triangleStar37.edgeSet) 2 = 28 := by
      rw [triangleStar37_edges]
      decide +kernel
    cases ceiling
    · change F.card < floorRhs 37 (Nat.card triangleStar37.edgeSet) 2
      rw [hFloor]
      omega
    · change F.card < ceilingRhs 37 (Nat.card triangleStar37.edgeSet) 2
      rw [hCeiling]
      omega

/-- Both ceiling readings first fail at order ten. -/
theorem minimum_ceiling (globalMode : Bool) : IsLeast (counterexampleOrders true globalMode) 10 := by
  refine ⟨⟨by decide, witness10, inferInstance, witness10_connected, witness10_violates globalMode⟩, ?_⟩
  rintro n ⟨hn, G, dec, hG, d, hmode, _, hfails⟩
  letI : DecidableRel G.Adj := dec
  letI : Nontrivial (Fin n) := fin_nontrivial hn
  by_contra! hsmall
  have hn' : Fintype.card (Fin n) ≤ 9 := by rw [Fintype.card_fin]; omega
  obtain ⟨F, hF, hr⟩ := connected_ceiling_holds_through9 G hG hmode hn'
  have hf := hfails F hF
  rw [Fintype.card_fin] at hr
  exact Nat.not_lt_of_ge hr hf

/-- The floor reading among even degrees first fails at order thirty. -/
theorem minimum_even_floor : IsLeast (counterexampleOrders false false) 30 := by
  refine ⟨⟨by decide, witness30, inferInstance, witness30_connected, witness30_violates⟩, ?_⟩
  rintro n ⟨hn, G, dec, hG, d, hmode, _, hfails⟩
  letI : DecidableRel G.Adj := dec
  letI : Nontrivial (Fin n) := fin_nontrivial hn
  by_contra! hsmall
  have hn' : Fintype.card (Fin n) ≤ 29 := by rw [Fintype.card_fin]; omega
  obtain ⟨F, hF, hr⟩ := connected_even_floor_holds_through29 G hG hmode hn'
  have hf := hfails F hF
  rw [Fintype.card_fin] at hr
  exact Nat.not_lt_of_ge hr hf

/-- The floor reading requiring a global degree mode first fails at order thirty-seven. -/
theorem minimum_global_floor : IsLeast (counterexampleOrders false true) 37 := by
  refine ⟨⟨by decide, triangleStar37, inferInstance, triangleStar37_connected,
    witness37_violates false true⟩, ?_⟩
  rintro n ⟨hn, G, dec, hG, d, hmode, hcap, hfails⟩
  letI : DecidableRel G.Adj := dec
  letI : Nontrivial (Fin n) := fin_nontrivial hn
  by_contra! hsmall
  have hn' : Fintype.card (Fin n) ≤ 36 := by rw [Fintype.card_fin]; omega
  obtain ⟨F, hF, hr⟩ := connected_global_floor_holds_through36 G hG hmode (hcap rfl) hn'
  have hf := hfails F hF
  rw [Fintype.card_fin] at hr
  exact Nat.not_lt_of_ge hr hf

/-- The smallest graph contradicting all four readings at once has order thirty-seven. -/
theorem minimum_simultaneous : IsLeast simultaneousCounterexampleOrders 37 := by
  refine ⟨⟨by decide, triangleStar37, inferInstance, triangleStar37_connected, witness37_violates⟩, ?_⟩
  rintro n ⟨hn, G, dec, hG, hViolates⟩
  exact minimum_global_floor.2 ⟨hn, G, dec, hG, hViolates false true⟩

#print axioms minimum_ceiling
#print axioms minimum_even_floor
#print axioms minimum_global_floor
#print axioms minimum_simultaneous

end Graffiti66
