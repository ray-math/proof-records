import ProofLab.Erdos1011FamilyRelabelPrice

/- Transport the particular selected tight structure rather than choosing a
   new one after relabelling. These conditions feed the special equality LP. -/

theorem erdos1011_relabel_dom {s : Nat} (π : Equiv.Perm (Fin s))
    {P B : Finset (Finset (Fin s))}
    (h : ∀ J ∈ B, J.card ≤ Erdos1011.supportHits P J) :
    ∀ J ∈ erdos1011RelabelFamily π B,
      J.card ≤ Erdos1011.supportHits (erdos1011RelabelFamily π P) J := by
  intro J hJ
  obtain ⟨I,hI,rfl⟩ := Finset.mem_map.mp hJ
  change (I.map π.toEmbedding).card ≤
    Erdos1011.supportHits (erdos1011RelabelFamily π P) (I.map π.toEmbedding)
  rw [Finset.card_map,erdos1011_relabel_supportHits]
  exact h I hI

theorem erdos1011_relabel_minimal {s : Nat} (π : Equiv.Perm (Fin s))
    {P B : Finset (Finset (Fin s))}
    (h : ∀ I ∈ P, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ ¬Disjoint I K) :
    ∀ I ∈ erdos1011RelabelFamily π P, ∃ K ∈ erdos1011RelabelFamily π B,
      Erdos1011.supportHits (erdos1011RelabelFamily π P) K = K.card ∧ ¬Disjoint I K := by
  intro I hI
  obtain ⟨I',hI',rfl⟩ := Finset.mem_map.mp hI
  obtain ⟨K,hK,ht,hmeet⟩ := h I' hI'
  refine ⟨K.map π.toEmbedding,Finset.mem_map.mpr ⟨K,hK,rfl⟩,?_⟩
  change Erdos1011.supportHits (erdos1011RelabelFamily π P) (K.map π.toEmbedding) =
    (K.map π.toEmbedding).card ∧ ¬Disjoint (I'.map π.toEmbedding) (K.map π.toEmbedding)
  rw [Finset.card_map,erdos1011_relabel_supportHits,Finset.disjoint_map]
  exact ⟨ht,hmeet⟩

theorem erdos1011_relabel_tight_cover {s : Nat} (π : Equiv.Perm (Fin s))
    {P B : Finset (Finset (Fin s))} {R : Finset (Fin s)}
    (h : ∀ v ∈ R, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ v ∈ K) :
    ∀ v ∈ R.map π.toEmbedding, ∃ K ∈ erdos1011RelabelFamily π B,
      Erdos1011.supportHits (erdos1011RelabelFamily π P) K = K.card ∧ v ∈ K := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨K,hK,ht,huK⟩ := h u hu
  refine ⟨K.map π.toEmbedding,Finset.mem_map.mpr ⟨K,hK,rfl⟩,?_⟩
  rw [Finset.card_map,erdos1011_relabel_supportHits]
  exact ⟨ht,Finset.mem_map.mpr ⟨u,huK,rfl⟩⟩

theorem erdos1011_relabel_nontight {s : Nat} (π : Equiv.Perm (Fin s))
    {P B : Finset (Finset (Fin s))} {R : Finset (Fin s)}
    (h : ∀ K ∈ B, ¬ K ⊆ R → K.card < Erdos1011.supportHits P K) :
    ∀ K ∈ erdos1011RelabelFamily π B, ¬ K ⊆ R.map π.toEmbedding →
      K.card < Erdos1011.supportHits (erdos1011RelabelFamily π P) K := by
  intro K hK hn
  obtain ⟨I,hI,rfl⟩ := Finset.mem_map.mp hK
  change ¬ I.map π.toEmbedding ⊆ R.map π.toEmbedding at hn
  change (I.map π.toEmbedding).card <
    Erdos1011.supportHits (erdos1011RelabelFamily π P) (I.map π.toEmbedding)
  rw [Finset.card_map,erdos1011_relabel_supportHits]
  exact h I hI (fun hs => hn (Finset.map_subset_map.mpr hs))

theorem erdos1011_relabel_hitCount {s : Nat} (π : Equiv.Perm (Fin s))
    (P : Finset (Finset (Fin s))) (v : Fin s) :
    Erdos1011.Packing.hitCount (erdos1011RelabelFamily π P)
      (fun I j => decide (j ∈ I)) (π v) =
      Erdos1011.Packing.hitCount P (fun I j => decide (j ∈ I)) v := by
  classical
  unfold Erdos1011.Packing.hitCount
  have hfilter : (erdos1011RelabelFamily π P).filter (fun I => decide (π v ∈ I)) =
      erdos1011RelabelFamily π (P.filter (fun I => decide (v ∈ I))) := by
    ext I
    constructor
    · intro hI
      obtain ⟨hI,hv⟩ := Finset.mem_filter.mp hI
      obtain ⟨J,hJ,rfl⟩ := Finset.mem_map.mp hI
      refine Finset.mem_map.mpr ⟨J,Finset.mem_filter.mpr ⟨hJ,?_⟩,rfl⟩
      change decide (π v ∈ J.map π.toEmbedding) = true at hv
      simpa using hv
    · intro hI
      obtain ⟨J,hJ,rfl⟩ := Finset.mem_map.mp hI
      obtain ⟨hJP,hv⟩ := Finset.mem_filter.mp hJ
      refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨J,hJP,rfl⟩,?_⟩
      change decide (π v ∈ J.map π.toEmbedding) = true
      simpa using hv
  rw [hfilter]
  simp [erdos1011RelabelFamily]

theorem erdos1011_relabel_singleton_capacity {s : Nat} (π : Equiv.Perm (Fin s))
    {P : Finset (Finset (Fin s))} {R J : Finset (Fin s)}
    (h : ∀ v ∈ R, v ∉ J →
      Erdos1011.Packing.hitCount P (fun I j => decide (j ∈ I)) v ≤ J.card) :
    ∀ v ∈ R.map π.toEmbedding, v ∉ J.map π.toEmbedding →
      Erdos1011.Packing.hitCount (erdos1011RelabelFamily π P)
        (fun I j => decide (j ∈ I)) v ≤ (J.map π.toEmbedding).card := by
  intro v hv hn
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
  change Erdos1011.Packing.hitCount (erdos1011RelabelFamily π P) (fun I j => decide (j ∈ I)) (π u) ≤ (J.map π.toEmbedding).card
  rw [Finset.card_map,erdos1011_relabel_hitCount]
  exact h u hu (fun huJ => hn (Finset.mem_map.mpr ⟨u,huJ,rfl⟩))

#print axioms erdos1011_relabel_dom
#print axioms erdos1011_relabel_minimal
#print axioms erdos1011_relabel_tight_cover
#print axioms erdos1011_relabel_nontight
#print axioms erdos1011_relabel_hitCount
#print axioms erdos1011_relabel_singleton_capacity
