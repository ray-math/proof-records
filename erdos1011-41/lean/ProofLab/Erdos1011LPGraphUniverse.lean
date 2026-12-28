import ProofLab.Erdos1011LPTightPrice

/- Relate the ordinary LP's extra-edge indicators to a labelled graph.
   The closing cycle edge is accounted for separately in the LP encoding. -/

def erdos1011LPGraphEdge {s : Nat} (ell : Nat)
    (K : SimpleGraph (Fin s)) [DecidableRel K.Adj] (i j : Nat) : Bool :=
  if i = 0 ∧ j = ell - 1 then false else
    if hi : i < s then
      if hj : j < s then decide (K.Adj ⟨i,hi⟩ ⟨j,hj⟩) else false
    else false

theorem erdos1011_lp_graphEdge_close {s ell : Nat}
    (K : SimpleGraph (Fin s)) [DecidableRel K.Adj] :
    erdos1011LPGraphEdge ell K 0 (ell - 1) = false := by
  simp [erdos1011LPGraphEdge]

theorem erdos1011_lp_graphEdge_adj {s ell i j : Nat}
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    (hi : i < s) (hj : j < s)
    (h : erdos1011LPGraphEdge ell K i j = true) :
    K.Adj ⟨i,hi⟩ ⟨j,hj⟩ := by
  by_cases hc : i = 0 ∧ j = ell - 1
  · simp [erdos1011LPGraphEdge, hc] at h
  · simpa [erdos1011LPGraphEdge, hc,hi,hj] using h

theorem erdos1011_lp_cycle_adj {s ell i : Nat}
    (hell : 2 ≤ ell) (hi : i < ell)
    {K : SimpleGraph (Fin s)}
    (hcyc : Erdos1011.cycleGraph s ell ≤ K)
    (h1 : i < s) (h2 : (if i + 1 < ell then i + 1 else 0) < s) :
    K.Adj ⟨i,h1⟩ ⟨if i + 1 < ell then i + 1 else 0,h2⟩ := by
  have heq : (if i + 1 < ell then i + 1 else 0) = (i + 1) % ell := by
    split
    · rw [Nat.mod_eq_of_lt (by assumption)]
    · have h : i+1=ell := by omega
      rw [h,Nat.mod_self]
  apply hcyc
  unfold Erdos1011.cycleGraph Erdos1011.cycleRel
  simp only [SimpleGraph.fromRel, ne_eq, Fin.mk.injEq]
  rw [heq]
  refine ⟨?_, Or.inl ⟨hi, Nat.mod_lt _ (by omega), Or.inl rfl⟩⟩
  intro h
  rcases Nat.lt_or_ge (i + 1) ell with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · have hsucc : i + 1 = ell := by omega
    rw [hsucc, Nat.mod_self] at h
    omega

theorem erdos1011_lp_graph_actual_universe
    {s ell alpha : Nat} (hell : 2 ≤ ell) (hells : ell ≤ s)
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    (hcyc : Erdos1011.cycleGraph s ell ≤ K)
    (hw : ∀ m, m < 2 ^ s → erdos1011Weight16 m = (erdos1011Decode s m).card)
    {A : Finset (Finset (Fin s))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin s)) ∧ I.card ≤ alpha) :
    A ⊆ erdos1011DecodeFamily s
      (erdos1011LPActualUniverse s ell alpha (erdos1011LPGraphEdge ell K)).toFinset := by
  intro I hI
  obtain ⟨hne,hind,hcap⟩ := hA I hI
  let m := erdos1011Encode s I
  have hm : m < 2 ^ s := erdos1011_encode_lt s I
  have hne0 : m ≠ 0 := by
    obtain ⟨v,hv⟩ := hne
    intro hzero
    have hb := erdos1011_testBit_encode (s := s) I v
    change m.testBit v.val = decide (v ∈ I) at hb
    rw [hzero] at hb
    simp [hv] at hb
  have hweight : erdos1011Weight16 m ≤ alpha := by
    rw [hw m hm]
    change (erdos1011Decode s (erdos1011Encode s I)).card ≤ alpha
    rwa [erdos1011_decode_encode]
  have hbit : ∀ v : Fin s, m.testBit v.val = true → v ∈ I := by
    intro v h
    have hb := erdos1011_testBit_encode (s := s) I v
    change m.testBit v.val = decide (v ∈ I) at hb
    rw [h] at hb
    simpa using hb.symm
  have hcycle : (List.range ell).all (fun i => !(m.testBit i &&
    m.testBit (if i + 1 < ell then i + 1 else 0))) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hiell := List.mem_range.mp hi
    have hi' : i < s := by omega
    have hj' : (if i + 1 < ell then i + 1 else 0) < s := by split <;> omega
    cases h : (m.testBit i && m.testBit (if i + 1 < ell then i + 1 else 0)) with
    | false => rfl
    | true =>
      exfalso
      have hh : m.testBit i = true ∧ m.testBit (if i + 1 < ell then i + 1 else 0) = true := by
        simpa only [Bool.and_eq_true] using h
      obtain ⟨hmi,hmj⟩ := hh
      have hadj := erdos1011_lp_cycle_adj hell hiell hcyc hi' hj'
      exact hind (hbit ⟨i,hi'⟩ hmi) (hbit ⟨_,hj'⟩ hmj) (K.ne_of_adj hadj) hadj
  have hU : m ∈ erdos1011CapUniverse s ell alpha := by
    unfold erdos1011CapUniverse
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hm,?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact ⟨⟨hne0,hweight⟩,hcycle⟩
  have hkill : erdos1011LPKilled s ell (erdos1011LPGraphEdge ell K) m = 0 := by
    unfold erdos1011LPKilled erdos1011LPInd
    split
    · rename_i h
      obtain ⟨p,hp,hcond⟩ := List.any_eq_true.mp h
      obtain ⟨⟨hmi,hmj⟩,he⟩ := by simpa only [Bool.and_eq_true] using hcond
      have hp' := erdos1011_mem_candPairs hp
      have hi' : p.1 < s := by omega
      have hj' : p.2 < s := hp'.2.1
      have hadj := erdos1011_lp_graphEdge_adj hi' hj' he
      exact False.elim (hind (hbit ⟨_,hi'⟩ hmi) (hbit ⟨_,hj'⟩ hmj)
        (K.ne_of_adj hadj) hadj)
    · rfl
  refine Finset.mem_image.mpr ⟨m,?_,erdos1011_decode_encode I⟩
  rw [List.mem_toFinset, erdos1011LPActualUniverse, List.mem_filter]
  exact ⟨hU,by simp [hkill]⟩

#print axioms erdos1011_lp_graph_actual_universe
