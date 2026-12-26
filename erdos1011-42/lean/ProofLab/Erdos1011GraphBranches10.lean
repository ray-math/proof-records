import ProofLab.Erdos1011GraphCaseS10A4L5
import ProofLab.Erdos1011GraphCaseS10A4L7
import ProofLab.Erdos1011GraphCaseS10A4L9
import ProofLab.Erdos1011GraphCaseS10A5L5
import ProofLab.Erdos1011GraphCaseS10A5L7
import ProofLab.Erdos1011GraphCaseS10A5L9
import ProofLab.Erdos1011GraphCaseS10A6L5Star
import ProofLab.Erdos1011GraphCaseS10A6L7Edge
import ProofLab.Erdos1011GraphCaseS10A7L5Edge
import ProofLab.Erdos1011OddCycleEdgeCap
import ProofLab.Erdos1011ExteriorClassification
import CycleExteriorTwo

theorem erdos1011_ten_labelled_le_73 {ell : Nat}
    (hell : ell = 5 ∨ ell = 7 ∨ ell = 9)
    {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph 10 ell ≤ K)
    {A B : Finset (Finset (Fin 10))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcovA : ∀ v : Fin 10, ∃ I ∈ A, v ∈ I)
    (hcovB : ∀ v : Fin 10, ∃ I ∈ B, v ∈ I)
    (hrichA : ∀ c : Fin 10 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ A, Erdos1011Rainbow c I)
    (hrichB : ∀ c : Fin 10 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ B, Erdos1011Rainbow c I) :
    K.edgeFinset.card + Erdos1011.supportSurplus A B ≤ 73 := by
  have hlow : 2 ≤ ell := by omega
  have hle : ell ≤ 10 := by omega
  have hw := erdos1011_weight16_eq_card_decode_10
  have cap := fun (I : Finset (Fin 10)) (hi : K.IsIndepSet (I : Set (Fin 10))) =>
    Erdos1011.Extension.cycle_independent hlow hle
      (fun u hu v hv hne hadj => hi hu hv hne (hcyc hadj))
  have hAU : ∀ {alpha : Nat}, (∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ alpha) →
      A ⊆ erdos1011DecodeFamily 10 (erdos1011LPActualUniverse 10 ell alpha (erdos1011LPGraphEdge ell K)).toFinset :=
    fun hc => erdos1011_lp_graph_actual_universe hlow hle hcyc hw
      (fun I hi => ⟨(hA I hi).1,(hA I hi).2,hc I (hA I hi).2⟩)
  have hBU : ∀ {alpha : Nat}, (∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ alpha) →
      B ⊆ erdos1011DecodeFamily 10 (erdos1011LPActualUniverse 10 ell alpha (erdos1011LPGraphEdge ell K)).toFinset :=
    fun hc => erdos1011_lp_graph_actual_universe hlow hle hcyc hw
      (fun I hi => ⟨(hB I hi).1,(hB I hi).2,hc I (hB I hi).2⟩)
  rcases hell with rfl | rfl | rfl
  · have he21 : K.edgeFinset.card ≤ 21 := Erdos1011.edges_of_pentagon (by decide : 5 ≤ 10) (by decide) htri hcyc
    by_cases hc4 : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 4
    · exact erdos1011_s10a4l5_graph_case htri hcyc hc4 he21 (hAU hc4) (hBU hc4) hcompat hcovA hcovB hrichA hrichB
    · by_cases hc5 : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 5
      · exact erdos1011_s10a5l5_graph_case htri hcyc hc5 he21 (hAU hc5) (hBU hc5) hcompat hcovA hcovB hrichA hrichB
      · by_cases hc6 : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 6
        · have he19 : K.edgeFinset.card ≤ 19 := by
            rcases Erdos1011.Extension.cycle_exterior_two_dichotomy (by decide : 2 ≤ 5) (by decide : 5 ≤ 10) K htri hcyc with h | h
            · exact False.elim (hc5 h)
            · exact h
          push_neg at hc5
          obtain ⟨J,hJ,hlarge⟩ := hc5
          have hext := erdos1011_large_indep_exterior_noMatching (by decide : 2 ≤ 5) (by decide : 5 ≤ 10) hcyc hJ (by omega)
          exact erdos1011_s10a6l5star_graph_case htri hcyc hc6 he19 hext (hAU hc6) (hBU hc6) hcompat hcovA hcovB hrichA hrichB
        · push_neg at hc6
          obtain ⟨J,hJ,hlarge⟩ := hc6
          have hext := erdos1011_large_indep_exterior_edgeless (by decide : 2 ≤ 5) (by decide : 5 ≤ 10) hcyc hJ (by omega)
          have he15 : K.edgeFinset.card ≤ 15 := erdos1011_exterior_edgeless_incidence (by decide : 2 ≤ 5) (by decide : 5 ≤ 10) htri hcyc hext
          exact erdos1011_s10a7l5edge_graph_case htri hcyc cap he15 hext (hAU cap) (hBU cap) hcompat hcovA hcovB hrichA hrichB
  · have he21 : K.edgeFinset.card ≤ 21 := erdos1011_cycle_incidence_mantel (by decide : 2 ≤ 7) (by decide : 7 ≤ 10) htri hcyc
    by_cases hc4 : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 4
    · exact erdos1011_s10a4l7_graph_case htri hcyc hc4 he21 (hAU hc4) (hBU hc4) hcompat hcovA hcovB hrichA hrichB
    · by_cases hc5 : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 5
      · exact erdos1011_s10a5l7_graph_case htri hcyc hc5 he21 (hAU hc5) (hBU hc5) hcompat hcovA hcovB hrichA hrichB
      · push_neg at hc5
        obtain ⟨J,hJ,hlarge⟩ := hc5
        have hext := erdos1011_large_indep_exterior_edgeless (by decide : 2 ≤ 7) (by decide : 7 ≤ 10) hcyc hJ (by omega)
        have he19 : K.edgeFinset.card ≤ 19 := erdos1011_exterior_edgeless_incidence (by decide : 2 ≤ 7) (by decide : 7 ≤ 10) htri hcyc hext
        exact erdos1011_s10a6l7edge_graph_case htri hcyc cap he19 hext (hAU cap) (hBU cap) hcompat hcovA hcovB hrichA hrichB
  · have he21 := erdos1011_c9_edge_cap_10 htri hcyc
    by_cases hc4 : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 4
    · exact erdos1011_s10a4l9_graph_case htri hcyc hc4 he21 (hAU hc4) (hBU hc4) hcompat hcovA hcovB hrichA hrichB
    · exact erdos1011_s10a5l9_graph_case htri hcyc cap he21 (hAU cap) (hBU cap) hcompat hcovA hcovB hrichA hrichB

#print axioms erdos1011_ten_labelled_le_73
