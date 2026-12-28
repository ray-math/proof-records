import ProofLab.Erdos1011LPGraphRainbowRows

/- Encode the bounded outside-support cover as the ordinary LP F list. -/

theorem erdos1011_lp_graph_cover_rows
    {s ell alpha : Nat} {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    {P B : Finset (Finset (Fin s))} {R : Finset (Fin s)}
    (hB : B ⊆ erdos1011DecodeFamily s
      (erdos1011LPActualUniverse s ell alpha (erdos1011LPGraphEdge ell K)).toFinset)
    (hnonTight : ∀ I ∈ B, ¬ I ⊆ R → I.card < Erdos1011.supportHits P I)
    (hcov : ∀ v : Fin s, ∃ I ∈ B, v ∈ I)
    (hrich : ∀ c : Fin s → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ B, Erdos1011Rainbow c I) :
    ∃ F : List Nat,
      (((erdos1011CoverCandidates s ell alpha (erdos1011Encode s R)).countP
          (fun I => I ∈ F) : Int) ≤ (Erdos1011.Packing.slack P B : Int)) ∧
      (∀ I ∈ erdos1011CoverCandidates s ell alpha (erdos1011Encode s R),
        I ∈ F → erdos1011LPKilled s ell (erdos1011LPGraphEdge ell K) I = 0) ∧
      (∀ v : Nat, v < s → ¬ (erdos1011Encode s R).testBit v →
        ∃ I ∈ erdos1011CoverCandidates s ell alpha (erdos1011Encode s R),
          I ∈ F ∧ I.testBit v) ∧
      (∀ col ∈ erdos1011ColouringLists s,
        ((List.range ell).all (fun i =>
          col[i]! != col[if i + 1 < ell then i + 1 else 0]!) = true) →
        1 ≤ ((((erdos1011CapUniverse s ell alpha).filter
              (fun I => erdos1011IsRainbowMask s I col)).filter
            (fun I => I &&& ((2 ^ s - 1) ^^^ erdos1011Encode s R) ≠ 0)).countP
              (fun I => I ∈ F) : Int) +
          (((erdos1011CandPairs s ell).filter (fun e =>
              col[e.1]! == col[e.2]!)).countP
                (fun e => erdos1011LPGraphEdge ell K e.1 e.2) : Int) +
          ((((erdos1011CapUniverse s ell alpha).filter
              (fun I => erdos1011IsRainbowMask s I col)).filter
            (fun I => I &&& ((2 ^ s - 1) ^^^ erdos1011Encode s R) = 0)).map
            (fun I => 1 - erdos1011LPKilled s ell (erdos1011LPGraphEdge ell K) I)).sum) := by
  classical
  obtain ⟨F,hFB,hout,hcovF,hcard,hsplit,_⟩ := erdos1011_lp_outside_family hnonTight hcov
  let Fmask := F.image (erdos1011Encode s)
  let L := Fmask.toList
  have hmem : ∀ I ∈ F, erdos1011Encode s I ∈ L := by
    intro I hI
    exact Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨I,hI,rfl⟩)
  have hactual : ∀ I ∈ B, erdos1011Encode s I ∈
      erdos1011LPActualUniverse s ell alpha (erdos1011LPGraphEdge ell K) :=
    fun I hI => erdos1011_lp_encode_actual_of_mem (hB hI)
  have houtside : ∀ I ∈ F,
      erdos1011Encode s I &&& ((2 ^ s - 1) ^^^ erdos1011Encode s R) ≠ 0 := by
    intro I hI heq
    have h := (erdos1011_lp_mask_outside_iff (erdos1011_encode_lt s I)
      (erdos1011_encode_lt s R)).mp heq
    rw [erdos1011_decode_encode,erdos1011_decode_encode] at h
    exact hout I hI h
  have hCand : ∀ I ∈ F, erdos1011Encode s I ∈
      erdos1011CoverCandidates s ell alpha (erdos1011Encode s R) := by
    intro I hI
    have hU := (List.mem_filter.mp (hactual I (hFB hI))).1
    unfold erdos1011CoverCandidates
    exact List.mem_filter.mpr ⟨hU,by simp [houtside I hI]⟩
  refine ⟨L,?_,?_,?_,?_⟩
  · let C := erdos1011CoverCandidates s ell alpha (erdos1011Encode s R)
    have hN : C.Nodup := (erdos1011_capUniverse_nodup s ell alpha).filter _
    have hcount : C.countP (fun I => I ∈ L) ≤ F.card := by
      rw [← hN.card_eq_countP (P := fun I => I ∈ L)]
      calc (C.toFinset.filter (fun I => I ∈ L)).card ≤ Fmask.card := by
            apply Finset.card_le_card
            intro I hI
            exact Finset.mem_toList.mp (Finset.mem_filter.mp hI).2
        _ ≤ F.card := Finset.card_image_le
    exact_mod_cast hcount.trans hcard
  · intro m _ hm
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hm)
    have h := (List.mem_filter.mp (hactual I (hFB hI))).2
    simpa using h
  · intro v hv hvR
    let i : Fin s := ⟨v,hv⟩
    have hiR : i ∉ R := by
      intro hi
      apply hvR
      have h := erdos1011_testBit_encode R i
      simpa [i,hi] using h
    obtain ⟨I,hI,hiI⟩ := hcovF i hiR
    refine ⟨erdos1011Encode s I,hCand I hI,hmem I hI,?_⟩
    have h := erdos1011_testBit_encode I i
    simpa [i,hiI] using h
  · intro col hcol hcycle
    let C := (erdos1011CandPairs s ell).filter (fun e => col[e.1]! == col[e.2]!)
    let U := (erdos1011CapUniverse s ell alpha).filter (fun I => erdos1011IsRainbowMask s I col)
    let Uin := U.filter (fun I => I &&& ((2^s-1) ^^^ erdos1011Encode s R) = 0)
    let Uout := U.filter (fun I => I &&& ((2^s-1) ^^^ erdos1011Encode s R) ≠ 0)
    let f := fun I => 1 - erdos1011LPKilled s ell (erdos1011LPGraphEdge ell K) I
    have hf : ∀ I ∈ Uin, 0 ≤ f I := by
      intro I _
      have h := erdos1011_killed_le_one s ell (erdos1011LPGraphEdge ell K) I
      dsimp [f]; omega
    have hs := erdos1011_lp_sum_map_nonneg Uin f hf
    change 1 ≤ (Uout.countP (fun I => I ∈ L) : Int) +
      (C.countP (fun e => erdos1011LPGraphEdge ell K e.1 e.2) : Int) +
      (Uin.map f).sum
    by_cases hzero : C.countP (fun e => erdos1011LPGraphEdge ell K e.1 e.2) = 0
    · have hp := erdos1011_lp_proper_colouring hcol hcycle hzero
      rcases hsplit (erdos1011LPColour hcol) (hrich _ hp) with hF | hR
      · obtain ⟨I,hI,hr⟩ := hF
        have hu := (List.mem_filter.mp (hactual I (hFB hI))).1
        have hR := erdos1011_lp_rainbow_mask_of_rainbow hcol hr
        have hm : erdos1011Encode s I ∈ Uout :=
          List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hu,hR⟩,by simp [houtside I hI]⟩
        have h1 := erdos1011_countP_pos_of_mem hm (p := fun I => I ∈ L) (by simp [hmem I hI])
        omega
      · obtain ⟨I,hI,hIR,hr⟩ := hR
        obtain ⟨hu,hkill⟩ := List.mem_filter.mp (hactual I hI)
        have hmask := (erdos1011_lp_mask_outside_iff (erdos1011_encode_lt s I)
          (erdos1011_encode_lt s R)).mpr (by rwa [erdos1011_decode_encode,erdos1011_decode_encode])
        have hR := erdos1011_lp_rainbow_mask_of_rainbow hcol hr
        have hm : erdos1011Encode s I ∈ Uin :=
          List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hu,hR⟩,by simp [hmask]⟩
        have h1 : 1 ≤ f (erdos1011Encode s I) := by simp [f,show erdos1011LPKilled s ell (erdos1011LPGraphEdge ell K) (erdos1011Encode s I) = 0 by simpa using hkill]
        have hsum := erdos1011_lp_sum_map_one_of_member Uin f hf hm h1
        omega
    · omega

#print axioms erdos1011_lp_graph_cover_rows
