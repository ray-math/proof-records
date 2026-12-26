import ProofLab.Erdos1011LPGraphConditions
import ProofLab.Erdos1011CycleGraphRelabel
import ProofLab.Erdos1011FamilyRelabelPrice

/- The actual LP mask universe is exactly the nonempty bounded independent
   supports of the labelled graph, not merely a superset. -/

theorem erdos1011_lp_actual_mask_indep {s ell alpha : Nat}
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj] {m : Nat}
    (hm : m ∈ erdos1011LPActualUniverse s ell alpha (erdos1011LPGraphEdge ell K)) :
    K.IsIndepSet (erdos1011Decode s m : Set (Fin s)) := by
  rw [erdos1011LPActualUniverse,List.mem_filter] at hm
  obtain ⟨hU,hkill⟩ := hm
  unfold erdos1011CapUniverse at hU
  obtain ⟨_,hc⟩ := List.mem_filter.mp hU
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
  have hcyc := hc.2
  have hord : ∀ i j : Fin s, i.val < j.val →
      i ∈ erdos1011Decode s m → j ∈ erdos1011Decode s m → ¬ K.Adj i j := by
    intro i j hij hi hj hadj
    have hmi := erdos1011_mem_decode.mp hi
    have hmj := erdos1011_mem_decode.mp hj
    by_cases hC : erdos1011IsCyclePair ell i.val j.val = true
    · obtain ⟨hjell,hsucc⟩ := erdos1011_lp_cyclePair_ordered hij hC
      have h := List.all_eq_true.mp hcyc i.val (List.mem_range.mpr (by omega))
      rw [if_pos (by omega),← hsucc,hmi,hmj] at h
      simp at h
    · have hCf : erdos1011IsCyclePair ell i.val j.val = false := by
        cases h' : erdos1011IsCyclePair ell i.val j.val <;> simp_all
      by_cases hclose : i.val = 0 ∧ j.val = ell-1
      · have hjell : j.val < ell := by omega
        have h := List.all_eq_true.mp hcyc j.val (List.mem_range.mpr hjell)
        rw [if_neg (by omega),← hclose.1,hmi,hmj] at h
        simp at h
      · have hp := erdos1011_lp_mem_candPairs_of hij j.isLt hCf
        have he : erdos1011LPGraphEdge ell K i.val j.val = true := by
          simp [erdos1011LPGraphEdge,hclose,i.isLt,j.isLt,hadj]
        have hsome : (erdos1011CandPairs s ell).any (fun e =>
          m.testBit e.1 && m.testBit e.2 && erdos1011LPGraphEdge ell K e.1 e.2) = true :=
          List.any_eq_true.mpr ⟨(i.val,j.val),hp,by simp [hmi,hmj,he]⟩
        simp [erdos1011LPKilled,erdos1011LPInd,hsome] at hkill
  intro i hi j hj hne hadj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hord i j hlt hi hj hadj
  · exact hord j i hgt hj hi hadj.symm

theorem erdos1011_lp_actual_family_iff {s ell alpha : Nat}
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    (hell : 2 ≤ ell) (hells : ell ≤ s) (hcyc : Erdos1011.cycleGraph s ell ≤ K)
    (hw : ∀ m, m < 2 ^ s → erdos1011Weight16 m = (erdos1011Decode s m).card)
    {I : Finset (Fin s)} :
    I ∈ erdos1011DecodeFamily s
      (erdos1011LPActualUniverse s ell alpha (erdos1011LPGraphEdge ell K)).toFinset ↔
    I.Nonempty ∧ K.IsIndepSet (I : Set (Fin s)) ∧ I.card ≤ alpha := by
  constructor
  · intro hI
    obtain ⟨m,hm,hdecode⟩ := Finset.mem_image.mp hI
    rw [List.mem_toFinset] at hm
    rw [← hdecode]
    have hU := (List.mem_filter.mp hm).1
    obtain ⟨hmlt,hm0,hcap⟩ := erdos1011_mem_capUniverse hU
    refine ⟨?_,erdos1011_lp_actual_mask_indep hm,?_⟩
    · by_contra hn
      have he : erdos1011Decode s m = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      apply hm0
      apply erdos1011_decode_inj hmlt (Nat.two_pow_pos s)
      rw [he]
      ext v
      simp [erdos1011_mem_decode]
    · rwa [hw m hmlt] at hcap
  · intro hI
    have hsub := erdos1011_lp_graph_actual_universe hell hells hcyc hw
      (A := {I}) (by intro J hJ; simp at hJ; subst J; exact hI)
    exact hsub (by simp)

theorem erdos1011_lp_actual_family_relabel {s ell alpha : Nat}
    (π : Equiv.Perm (Fin s)) (hell : 2 ≤ ell) (hells : ell ≤ s)
    (hπ : Erdos1011CyclePullback π hells)
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    (hcyc : Erdos1011.cycleGraph s ell ≤ K)
    (hw : ∀ m, m < 2 ^ s → erdos1011Weight16 m = (erdos1011Decode s m).card) :
    erdos1011RelabelFamily π
      (erdos1011DecodeFamily s (erdos1011LPActualUniverse s ell alpha (erdos1011LPGraphEdge ell K)).toFinset) =
      erdos1011DecodeFamily s (erdos1011LPActualUniverse s ell alpha
        (erdos1011LPGraphEdge ell (K.comap π.symm))).toFinset := by
  classical
  have hcyc' := erdos1011_relabel_cycleGraph π hells hell hπ hcyc
  ext I
  constructor
  · intro hI
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_map.mp hI
    obtain ⟨hne,hind,hcap⟩ := (erdos1011_lp_actual_family_iff hell hells hcyc hw).mp hJ
    apply (erdos1011_lp_actual_family_iff hell hells hcyc' hw).mpr
    change (J.map π.toEmbedding).Nonempty ∧ (K.comap π.symm).IsIndepSet (J.map π.toEmbedding : Set (Fin s)) ∧ (J.map π.toEmbedding).card ≤ alpha
    exact ⟨hne.map,erdos1011_relabel_indep π hind,by simpa using hcap⟩
  · intro hI
    obtain ⟨hne,hind,hcap⟩ := (erdos1011_lp_actual_family_iff hell hells hcyc' hw).mp hI
    let J := I.map π.symm.toEmbedding
    have hj : J.map π.toEmbedding = I := by simp [J,Finset.map_map]
    have hind' := erdos1011_relabel_indep π.symm hind
    have hK : (K.comap π.symm).comap π = K := by ext u v; simp [SimpleGraph.comap_adj]
    change ((K.comap π.symm).comap π).IsIndepSet (J : Set (Fin s)) at hind'
    rw [hK] at hind'
    have hJ : J ∈ erdos1011DecodeFamily s
        (erdos1011LPActualUniverse s ell alpha (erdos1011LPGraphEdge ell K)).toFinset :=
      (erdos1011_lp_actual_family_iff hell hells hcyc hw).mpr
        ⟨hne.map,hind',by simpa [J] using hcap⟩
    exact Finset.mem_map.mpr ⟨J,hJ,hj⟩

#print axioms erdos1011_lp_actual_mask_indep
#print axioms erdos1011_lp_actual_family_iff
#print axioms erdos1011_lp_actual_family_relabel
