import ProofLab.Erdos1011LPTightPrice
import ProofLab.Erdos1011CycleRelabel

/- Relabel graph and support families by a bijection. All weights, hit
   counts, surplus and slack remain unchanged. This is separate from
   the actual representative-coverage certificates. -/

def erdos1011SupportEmbedding {s : Nat} (π : Equiv.Perm (Fin s)) :
    Finset (Fin s) ↪ Finset (Fin s) :=
  ⟨fun I => I.map π.toEmbedding,Finset.map_injective π.toEmbedding⟩

def erdos1011RelabelFamily {s : Nat} (π : Equiv.Perm (Fin s))
    (A : Finset (Finset (Fin s))) : Finset (Finset (Fin s)) :=
  A.map (erdos1011SupportEmbedding π)

theorem erdos1011_relabel_supportWeight {s : Nat} (π : Equiv.Perm (Fin s))
    (A : Finset (Finset (Fin s))) :
    Erdos1011.supportWeight (erdos1011RelabelFamily π A) = Erdos1011.supportWeight A := by
  unfold Erdos1011.supportWeight erdos1011RelabelFamily
  rw [Finset.sum_map]
  simp [erdos1011SupportEmbedding]

theorem erdos1011_relabel_supportHits {s : Nat} (π : Equiv.Perm (Fin s))
    (A : Finset (Finset (Fin s))) (J : Finset (Fin s)) :
    Erdos1011.supportHits (erdos1011RelabelFamily π A) (J.map π.toEmbedding) =
      Erdos1011.supportHits A J := by
  unfold Erdos1011.supportHits erdos1011RelabelFamily
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro I _
  simp [erdos1011SupportEmbedding,Finset.disjoint_map]

theorem erdos1011_relabel_supportCross {s : Nat} (π : Equiv.Perm (Fin s))
    (A B : Finset (Finset (Fin s))) :
    Erdos1011.supportCross (erdos1011RelabelFamily π A) (erdos1011RelabelFamily π B) =
      Erdos1011.supportCross A B := by
  unfold Erdos1011.supportCross
  unfold erdos1011RelabelFamily at *
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro J _
  exact erdos1011_relabel_supportHits π A J

theorem erdos1011_relabel_supportSurplus {s : Nat} (π : Equiv.Perm (Fin s))
    (A B : Finset (Finset (Fin s))) :
    Erdos1011.supportSurplus (erdos1011RelabelFamily π A) (erdos1011RelabelFamily π B) =
      Erdos1011.supportSurplus A B := by
  unfold Erdos1011.supportSurplus
  rw [erdos1011_relabel_supportWeight,erdos1011_relabel_supportWeight,
    erdos1011_relabel_supportCross]

theorem erdos1011_relabel_slack {s : Nat} (π : Equiv.Perm (Fin s))
    (P B : Finset (Finset (Fin s))) :
    Erdos1011.Packing.slack (erdos1011RelabelFamily π P) (erdos1011RelabelFamily π B) =
      Erdos1011.Packing.slack P B := by
  unfold Erdos1011.Packing.slack
  unfold erdos1011RelabelFamily at *
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro J _
  change Erdos1011.supportHits (erdos1011RelabelFamily π P) (J.map π.toEmbedding) -
      (J.map π.toEmbedding).card = _
  rw [erdos1011_relabel_supportHits,Finset.card_map]

theorem erdos1011_relabel_degreeCompatible {s : Nat} (π : Equiv.Perm (Fin s))
    {A B : Finset (Finset (Fin s))} (h : Erdos1011.DegreeCompatible A B) :
    Erdos1011.DegreeCompatible (erdos1011RelabelFamily π A) (erdos1011RelabelFamily π B) := by
  constructor
  · intro I hI
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_map.mp hI
    change (J.map π.toEmbedding).card ≤
      Erdos1011.supportHits (erdos1011RelabelFamily π B) (J.map π.toEmbedding)
    rw [Finset.card_map,erdos1011_relabel_supportHits]
    exact h.1 J hJ
  · intro I hI
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_map.mp hI
    change (J.map π.toEmbedding).card ≤
      Erdos1011.supportHits (erdos1011RelabelFamily π A) (J.map π.toEmbedding)
    rw [Finset.card_map,erdos1011_relabel_supportHits]
    exact h.2 J hJ

theorem erdos1011_relabel_indep {s : Nat} (π : Equiv.Perm (Fin s))
    {K : SimpleGraph (Fin s)} {I : Finset (Fin s)}
    (h : K.IsIndepSet (I : Set (Fin s))) :
    (K.comap π.symm).IsIndepSet (I.map π.toEmbedding : Set (Fin s)) := by
  intro u hu v hv hne hadj
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hv
  apply h ha hb (fun hab => hne (congrArg π hab))
  simpa [SimpleGraph.comap_adj] using hadj

theorem erdos1011_relabel_graph_family {s : Nat} (π : Equiv.Perm (Fin s))
    {K : SimpleGraph (Fin s)} {A : Finset (Finset (Fin s))} {alpha : Nat}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin s)) ∧ I.card ≤ alpha) :
    ∀ J ∈ erdos1011RelabelFamily π A, J.Nonempty ∧
      (K.comap π.symm).IsIndepSet (J : Set (Fin s)) ∧ J.card ≤ alpha := by
  intro J hJ
  obtain ⟨I,hI,rfl⟩ := Finset.mem_map.mp hJ
  obtain ⟨hne,hind,hcap⟩ := hA I hI
  change (I.map π.toEmbedding).Nonempty ∧
    (K.comap π.symm).IsIndepSet (I.map π.toEmbedding : Set (Fin s)) ∧
    (I.map π.toEmbedding).card ≤ alpha
  exact ⟨hne.map,erdos1011_relabel_indep π hind,by simpa using hcap⟩

theorem erdos1011_relabel_coverage {s : Nat} (π : Equiv.Perm (Fin s))
    {B : Finset (Finset (Fin s))} (h : ∀ v : Fin s, ∃ I ∈ B, v ∈ I) :
    ∀ v : Fin s, ∃ I ∈ erdos1011RelabelFamily π B, v ∈ I := by
  intro v
  obtain ⟨I,hI,hv⟩ := h (π.symm v)
  refine ⟨I.map π.toEmbedding,Finset.mem_map.mpr ⟨I,hI,rfl⟩,?_⟩
  exact Finset.mem_map.mpr ⟨π.symm v,hv,by simp⟩

theorem erdos1011_relabel_rainbow {s : Nat} (π : Equiv.Perm (Fin s))
    {B : Finset (Finset (Fin s))} {c : Fin s → Fin 3}
    (h : ∃ I ∈ B, Erdos1011Rainbow (c ∘ π) I) :
    ∃ I ∈ erdos1011RelabelFamily π B, Erdos1011Rainbow c I := by
  obtain ⟨I,hI,hc⟩ := h
  refine ⟨I.map π.toEmbedding,Finset.mem_map.mpr ⟨I,hI,rfl⟩,?_⟩
  intro d
  obtain ⟨v,hv,hcolor⟩ := hc d
  exact ⟨π v,Finset.mem_map.mpr ⟨v,hv,rfl⟩,hcolor⟩

#print axioms erdos1011_relabel_supportSurplus
#print axioms erdos1011_relabel_slack
#print axioms erdos1011_relabel_degreeCompatible
#print axioms erdos1011_relabel_graph_family
#print axioms erdos1011_relabel_coverage
#print axioms erdos1011_relabel_rainbow
