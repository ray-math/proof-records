import ProofLab.Erdos1011N41GraphCaseS9A4L5
import ProofLab.Erdos1011N41GraphCaseS9A4L7
import ProofLab.Erdos1011N41GraphCaseS9A4L9
import ProofLab.Erdos1011N41GraphCaseS9A5L5Actual
import ProofLab.Erdos1011N41GraphCaseS9A5L7Actual
import ProofLab.Erdos1011N41GraphCaseS9A6L5Edge
import ProofLab.Erdos1011OddCycleEdgeCap
import ProofLab.Erdos1011ExteriorClassification
import CycleExteriorTwo
import CycleExterior
import ProofLab.Erdos1011N41StructuredS9Caps
namespace ProofLab.Erdos1011N41

/- The exhaustive nine-vertex structural cases: odd cycle 5,7,9;
   independence cap partition and exterior restrictions. -/
theorem erdos1011_nine_labelled_le_55_actual {ell : Nat}
    (hell : ell = 5 ∨ ell = 7 ∨ ell = 9)
    {K : SimpleGraph (Fin 9)} [DecidableRel K.Adj]
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph 9 ell ≤ K)
    {A B : Finset (Finset (Fin 9))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 9)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 9)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcaps : K.edgeFinset.card ≤ 15 → Erdos1011.supportSurplus A B ≤ 41 →
      (erdos1011EncodeFamily 9 A).card ≤ 15 ∧ (erdos1011EncodeFamily 9 B).card ≤ 15)
    (hcovA : ∀ v : Fin 9, ∃ I ∈ A, v ∈ I)
    (hcovB : ∀ v : Fin 9, ∃ I ∈ B, v ∈ I)
    (hrichA : ∀ c : Fin 9 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ A, Erdos1011Rainbow c I)
    (hrichB : ∀ c : Fin 9 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ B, Erdos1011Rainbow c I) :
    K.edgeFinset.card + Erdos1011.supportSurplus A B ≤ 55 := by
  have hlow : 2 ≤ ell := by omega
  have hle : ell ≤ 9 := by omega
  have hw := erdos1011_weight16_eq_card_decode_9
  have cap := fun (I : Finset (Fin 9)) (hi : K.IsIndepSet (I : Set (Fin 9))) =>
    Erdos1011.Extension.cycle_independent hlow hle
      (fun u hu v hv hne hadj => hi hu hv hne (hcyc hadj))
  have hAU : ∀ {alpha : Nat}, (∀ I : Finset (Fin 9), K.IsIndepSet (I : Set (Fin 9)) → I.card ≤ alpha) →
      A ⊆ erdos1011DecodeFamily 9 (erdos1011LPActualUniverse 9 ell alpha (erdos1011LPGraphEdge ell K)).toFinset :=
    fun hc => erdos1011_lp_graph_actual_universe hlow hle hcyc hw
      (fun I hi => ⟨(hA I hi).1,(hA I hi).2,hc I (hA I hi).2⟩)
  have hBU : ∀ {alpha : Nat}, (∀ I : Finset (Fin 9), K.IsIndepSet (I : Set (Fin 9)) → I.card ≤ alpha) →
      B ⊆ erdos1011DecodeFamily 9 (erdos1011LPActualUniverse 9 ell alpha (erdos1011LPGraphEdge ell K)).toFinset :=
    fun hc => erdos1011_lp_graph_actual_universe hlow hle hcyc hw
      (fun I hi => ⟨(hB I hi).1,(hB I hi).2,hc I (hB I hi).2⟩)
  rcases hell with rfl | rfl | rfl
  · have he17 : K.edgeFinset.card ≤ 17 := Erdos1011.edges_of_pentagon (by decide : 5 ≤ 9) (by decide) htri hcyc
    by_cases hc4 : ∀ I : Finset (Fin 9), K.IsIndepSet (I : Set (Fin 9)) → I.card ≤ 4
    · exact erdos1011_n41_s9a4l5_graph_case htri hcyc hc4 he17 (hAU hc4) (hBU hc4) hcompat hcovA hcovB hrichA hrichB
    · by_cases hc5 : ∀ I : Finset (Fin 9), K.IsIndepSet (I : Set (Fin 9)) → I.card ≤ 5
      · have he16 : K.edgeFinset.card ≤ 16 := by
          rcases Erdos1011.Extension.cycle_exterior_two_dichotomy (by decide : 2 ≤ 5) (by decide : 5 ≤ 9) K htri hcyc with h | h
          · exact False.elim (hc4 h)
          · exact h
        exact erdos1011_n41_s9a5l5_graph_case_actual htri hcyc hc5 he16 (hAU hc5) (hBU hc5) hcompat hcaps hcovA hcovB hrichA hrichB
      · push_neg at hc5
        obtain ⟨J,hJ,hlarge⟩ := hc5
        have hext := erdos1011_large_indep_exterior_edgeless (by decide : 2 ≤ 5) (by decide : 5 ≤ 9) hcyc hJ (by omega)
        have he13 : K.edgeFinset.card ≤ 13 := erdos1011_exterior_edgeless_incidence (by decide : 2 ≤ 5) (by decide : 5 ≤ 9) htri hcyc hext
        exact erdos1011_n41_s9a6l5edge_graph_case htri hcyc cap he13 hext (hAU cap) (hBU cap) hcompat hcovA hcovB hrichA hrichB
  · have he17 : K.edgeFinset.card ≤ 17 := erdos1011_cycle_incidence_mantel (by decide : 2 ≤ 7) (by decide : 7 ≤ 9) htri hcyc
    by_cases hc4 : ∀ I : Finset (Fin 9), K.IsIndepSet (I : Set (Fin 9)) → I.card ≤ 4
    · exact erdos1011_n41_s9a4l7_graph_case htri hcyc hc4 he17 (hAU hc4) (hBU hc4) hcompat hcovA hcovB hrichA hrichB
    · have he16 : K.edgeFinset.card ≤ 16 := by
        rcases Erdos1011.Extension.cycle_exterior_dichotomy (by decide : 2 ≤ 7) (by decide : 7 ≤ 9) K htri hcyc with h | h
        · exact False.elim (hc4 h)
        · exact h
      exact erdos1011_n41_s9a5l7_graph_case_actual htri hcyc cap he16 (hAU cap) (hBU cap) hcompat hcaps hcovA hcovB hrichA hrichB
  · exact erdos1011_n41_s9a4l9_graph_case htri hcyc cap (erdos1011_c9_edge_cap_9 htri hcyc)
      (hAU cap) (hBU cap) hcompat hcovA hcovB hrichA hrichB

#print axioms erdos1011_nine_labelled_le_55_actual

end ProofLab.Erdos1011N41
