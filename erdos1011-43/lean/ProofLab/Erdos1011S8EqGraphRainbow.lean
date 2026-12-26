import ProofLab.Erdos1011S8EqSelectedPremises
import ProofLab.Erdos1011LPGraphCoverRows

theorem erdos1011_s8eq_graph_family_rainbow {ell alpha : Nat}
    {K : SimpleGraph (Fin 8)} [DecidableRel K.Adj] {B : Finset (Finset (Fin 8))}
    (hrich : ∀ c : Fin 8 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ B, Erdos1011Rainbow c I) :
    erdos1011S8EqPremise_hrainbowB ell alpha (erdos1011LPGraphEdge ell K) (erdos1011EncodeFamily 8 B) := by
  intro col hcol hcycle _ _
  let C := (erdos1011CandPairs 8 ell).filter (fun e => col[e.1]! == col[e.2]!)
  change 1 ≤ (C.countP (fun e => erdos1011LPGraphEdge ell K e.1 e.2) : Int) +
    (((erdos1011EncodeFamily 8 B).filter (fun I => erdos1011IsRainbowMask 8 I col = true)).card : Int)
  by_cases hz : C.countP (fun e => erdos1011LPGraphEdge ell K e.1 e.2) = 0
  · have hp := erdos1011_lp_proper_colouring hcol hcycle hz
    obtain ⟨I,hI,hr⟩ := hrich _ hp
    have hm := erdos1011_lp_rainbow_mask_of_rainbow hcol hr
    have hpos : 0 < ((erdos1011EncodeFamily 8 B).filter (fun I => erdos1011IsRainbowMask 8 I col = true)).card :=
      Finset.card_pos.mpr ⟨erdos1011Encode 8 I,
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨I,hI,rfl⟩,hm⟩⟩
    omega
  · omega

theorem erdos1011_s8eq_graph_qcrit {ell alpha : Nat}
    {K : SimpleGraph (Fin 8)} [DecidableRel K.Adj] {B P : Finset (Finset (Fin 8))}
    {R : Finset (Fin 8)}
    (hB : B ⊆ erdos1011DecodeFamily 8
      (erdos1011LPActualUniverse 8 ell alpha (erdos1011LPGraphEdge ell K)).toFinset)
    (hnonTight : ∀ I ∈ B, ¬ I ⊆ R → I.card < Erdos1011.supportHits P I)
    (hrich : ∀ c : Fin 8 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ B, Erdos1011Rainbow c I) :
    erdos1011S8EqPremise_hqcrit ell alpha (erdos1011Encode 8 R) (erdos1011LPGraphEdge ell K)
      (erdos1011EncodeFamily 8 B) (erdos1011EncodeFamily 8 P) := by
  intro col hcol hcycle _ hnil
  let C := (erdos1011CandPairs 8 ell).filter (fun e => col[e.1]! == col[e.2]!)
  change 1 ≤ (C.countP (fun e => erdos1011LPGraphEdge ell K e.1 e.2) : Int) +
    (((((erdos1011EncodeFamily 8 B).filter (fun I =>
      erdos1011Weight16 I < erdos1011CrossCount (erdos1011EncodeFamily 8 P) I)).filter
        (fun I => erdos1011IsRainbowMask 8 I col = true)).card : Nat) : Int)
  by_cases hz : C.countP (fun e => erdos1011LPGraphEdge ell K e.1 e.2) = 0
  · have hp := erdos1011_lp_proper_colouring hcol hcycle hz
    obtain ⟨I,hI,hr⟩ := hrich _ hp
    have hrm := erdos1011_lp_rainbow_mask_of_rainbow hcol hr
    have hu := (erdos1011_encodeFamily_actual hB (erdos1011Encode 8 I)
      (Finset.mem_image.mpr ⟨I,hI,rfl⟩)).1
    have hnot : ¬ I ⊆ R := by
      intro hs
      have hout := (erdos1011_lp_mask_outside_iff (erdos1011_encode_lt 8 I)
        (erdos1011_encode_lt 8 R)).mpr (by rwa [erdos1011_decode_encode,erdos1011_decode_encode])
      have hm : erdos1011Encode 8 I ∈
          (((erdos1011CapUniverse 8 ell alpha).filter
            (fun I => erdos1011IsRainbowMask 8 I col)).filter
            (fun K => K &&& ((2 ^ 8 - 1) ^^^ erdos1011Encode 8 R) = 0)) :=
        List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hu,hrm⟩,by exact decide_eq_true hout⟩
      rw [hnil] at hm
      exact List.not_mem_nil hm
    have hlt := hnonTight I hI hnot
    have hlt' : erdos1011Weight16 (erdos1011Encode 8 I) <
        erdos1011CrossCount (erdos1011EncodeFamily 8 P) (erdos1011Encode 8 I) := by
      rw [erdos1011_weight16_eq_card_decode_8 _ (erdos1011_encode_lt 8 I),
        erdos1011_decode_encode,erdos1011_encodeFamily_cross]
      exact hlt
    have hpos : 0 < ((((erdos1011EncodeFamily 8 B).filter (fun I =>
      erdos1011Weight16 I < erdos1011CrossCount (erdos1011EncodeFamily 8 P) I)).filter
        (fun I => erdos1011IsRainbowMask 8 I col = true)).card) :=
      Finset.card_pos.mpr ⟨erdos1011Encode 8 I,Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨I,hI,rfl⟩,hlt'⟩,hrm⟩⟩
    omega
  · omega

#print axioms erdos1011_s8eq_graph_family_rainbow
#print axioms erdos1011_s8eq_graph_qcrit
