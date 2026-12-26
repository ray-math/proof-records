import ProofLab.Erdos1011GraphCaseS8L5Conditional
import ProofLab.Erdos1011GraphCaseS8L7
import ProofLab.Erdos1011OddCycleEdgeCap

theorem erdos1011_eight_labelled_le_40_conditional {ell : Nat}
    (hell : ell = 5 ∨ ell = 7)
    {K : SimpleGraph (Fin 8)} [DecidableRel K.Adj]
    (hmissing : ∀ k ∈ erdos1011S8L5MissingTypes, erdos1011OrdinaryS8L5Closed k.1 k.2.1 k.2.2)
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph 8 ell ≤ K)
    {A B : Finset (Finset (Fin 8))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 8)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 8)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcovA : ∀ v : Fin 8, ∃ I ∈ A, v ∈ I)
    (hcovB : ∀ v : Fin 8, ∃ I ∈ B, v ∈ I)
    (hrichA : ∀ c : Fin 8 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ A, Erdos1011Rainbow c I)
    (hrichB : ∀ c : Fin 8 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ B, Erdos1011Rainbow c I) :
    K.edgeFinset.card + Erdos1011.supportSurplus A B ≤ 40 := by
  have hlow : 2 ≤ ell := by omega
  have hle : ell ≤ 8 := by omega
  have hw := erdos1011_weight16_eq_card_decode_8
  have cap := fun (I : Finset (Fin 8)) (hi : K.IsIndepSet (I : Set (Fin 8))) =>
    Erdos1011.Extension.cycle_independent hlow hle
      (fun u hu v hv hne hadj => hi hu hv hne (hcyc hadj))
  have hAU : ∀ {alpha : Nat}, (∀ I : Finset (Fin 8), K.IsIndepSet (I : Set (Fin 8)) → I.card ≤ alpha) →
      A ⊆ erdos1011DecodeFamily 8 (erdos1011LPActualUniverse 8 ell alpha (erdos1011LPGraphEdge ell K)).toFinset :=
    fun hc => erdos1011_lp_graph_actual_universe hlow hle hcyc hw
      (fun I hi => ⟨(hA I hi).1,(hA I hi).2,hc I (hA I hi).2⟩)
  have hBU : ∀ {alpha : Nat}, (∀ I : Finset (Fin 8), K.IsIndepSet (I : Set (Fin 8)) → I.card ≤ alpha) →
      B ⊆ erdos1011DecodeFamily 8 (erdos1011LPActualUniverse 8 ell alpha (erdos1011LPGraphEdge ell K)).toFinset :=
    fun hc => erdos1011_lp_graph_actual_universe hlow hle hcyc hw
      (fun I hi => ⟨(hB I hi).1,(hB I hi).2,hc I (hB I hi).2⟩)
  rcases hell with rfl | rfl
  · have he13 : K.edgeFinset.card ≤ 13 := Erdos1011.edges_of_pentagon (by decide : 5 ≤ 8) (by decide) htri hcyc
    exact erdos1011_s8l5_graph_case_conditional hmissing htri hcyc cap he13 (hAU cap) (hBU cap) hcompat hcovA hcovB hrichA hrichB
  · have he13 : K.edgeFinset.card ≤ 13 := erdos1011_cycle_incidence_mantel (by decide : 2 ≤ 7) (by decide : 7 ≤ 8) htri hcyc
    exact erdos1011_s8l7_graph_case htri hcyc cap he13 (hAU cap) (hBU cap) hcompat hcovA hcovB hrichA hrichB

#print axioms erdos1011_eight_labelled_le_40_conditional
