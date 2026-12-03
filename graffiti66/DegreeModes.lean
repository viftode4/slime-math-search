import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace Graffiti66

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of vertices having a specified degree in the original graph. -/
def frequency (d : Nat) : Nat :=
  (Finset.univ.filter fun v ↦ G.degree v = d).card

/-- An eligible degree wins when its frequency is larger, or its complement degree is
    smaller at equal frequency. The positive-frequency hypothesis excludes empty modes. -/
def WinsEvenMode (d : Nat) : Prop :=
  0 < frequency G d ∧ Even (Fintype.card V - 1 - d) ∧
    ∀ k, 0 < frequency G k → Even (Fintype.card V - 1 - k) →
      frequency G k ≤ frequency G d ∧ (frequency G k = frequency G d → k ≤ d)

/-- At even order, if degree-one vertices provide the even mode of the complement
    with the smallest-complement-degree tie rule, there are at least two of them. -/
theorem leaves_ge_two_of_winsEvenMode (hn : Even (Fintype.card V))
    (hmode : WinsEvenMode G 1) : 2 ≤ frequency G 1 := by
  by_contra! hleaves
  have hone : frequency G 1 = 1 := by
    have := hmode.1
    omega
  have hnempty : (Finset.univ.filter fun v ↦ G.degree v = 1).Nonempty :=
    Finset.card_pos.mp hmode.1
  obtain ⟨v, hv⟩ := hnempty
  have hvone : G.degree v = 1 := (Finset.mem_filter.mp hv).2
  obtain ⟨w, hwv, hwodd⟩ := G.exists_ne_odd_degree_of_exists_odd_degree v
    (by simp [hvone])
  have hwne : G.degree w ≠ 1 := by
    intro h
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hone
    have hw : w ∈ Finset.univ.filter (fun v ↦ G.degree v = 1) := by simp [h]
    rw [hu, Finset.mem_singleton] at hv hw
    exact hwv (hw.trans hv.symm)
  have hwfreq : 0 < frequency G (G.degree w) :=
    Finset.card_pos.mpr ⟨w, by simp⟩
  have hwlt := G.degree_lt_card_verts w
  have hwparity : Even (Fintype.card V - 1 - G.degree w) := by
    obtain ⟨a, ha⟩ := hn
    obtain ⟨b, hb⟩ := hwodd
    exact ⟨a - b - 1, by omega⟩
  obtain ⟨hfreq, htie⟩ := hmode.2.2 _ hwfreq hwparity
  have hdeg := htie (by omega)
  obtain ⟨b, hb⟩ := hwodd
  omega

#print axioms leaves_ge_two_of_winsEvenMode

end Graffiti66
