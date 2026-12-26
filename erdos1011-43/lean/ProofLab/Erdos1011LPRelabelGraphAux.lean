import ProofLab.Erdos1011LPGraphActualIff
import ProofLab.Erdos1011LPSelectedPrice
import ProofLab.Erdos1011LPPriceBound

theorem erdos1011_relabel_cap {s alpha : Nat} (π : Equiv.Perm (Fin s))
    {K : SimpleGraph (Fin s)}
    (hcap : ∀ I : Finset (Fin s), K.IsIndepSet (I : Set (Fin s)) → I.card ≤ alpha) :
    ∀ I : Finset (Fin s), (K.comap π.symm).IsIndepSet (I : Set (Fin s)) → I.card ≤ alpha := by
  intro I hI
  have h := erdos1011_relabel_indep π.symm hI
  have heq : (K.comap π.symm).comap π = K := by ext u v; simp
  change ((K.comap π.symm).comap π).IsIndepSet (I.map π.symm.toEmbedding : Set (Fin s)) at h
  rw [heq] at h
  simpa using hcap _ h

theorem erdos1011_relabel_rich {s : Nat} (π : Equiv.Perm (Fin s)) {K : SimpleGraph (Fin s)}
    {B : Finset (Finset (Fin s))}
    (h : ∀ c : Fin s → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) → ∃ I ∈ B, Erdos1011Rainbow c I) :
    ∀ c : Fin s → Fin 3, (∀ i j, (K.comap π.symm).Adj i j → c i ≠ c j) →
      ∃ I ∈ erdos1011RelabelFamily π B, Erdos1011Rainbow c I := by
  intro c hc
  apply erdos1011_relabel_rainbow π
  apply h
  intro i j hij
  apply hc (π i) (π j)
  change K.Adj (π.symm (π i)) (π.symm (π j))
  simpa using hij

theorem erdos1011_relabel_encode {s : Nat} (π : Equiv.Perm (Fin s)) (I : Finset (Fin s)) :
    erdos1011RelabelMask s π (erdos1011Encode s I) = erdos1011Encode s (I.map π.toEmbedding) := by
  unfold erdos1011RelabelMask
  rw [erdos1011_decode_encode]

theorem erdos1011_encode_full_iff {s : Nat} (I : Finset (Fin s)) :
    erdos1011Encode s I = 2 ^ s - 1 ↔ I = Finset.univ := by
  have h := erdos1011_decode_eq_univ_iff (erdos1011_encode_lt s I)
  rw [erdos1011_decode_encode] at h
  exact h.symm

theorem erdos1011_relabel_map_univ_iff {s : Nat} (π : Equiv.Perm (Fin s)) (I : Finset (Fin s)) :
    I.map π.toEmbedding = Finset.univ ↔ I = Finset.univ := by
  have hh : (Finset.univ : Finset (Fin s)).map π.toEmbedding = Finset.univ := by simp
  constructor
  · intro h
    apply Finset.map_injective π.toEmbedding
    exact h.trans hh.symm
  · intro h
    rw [h,hh]

#print axioms erdos1011_relabel_cap
#print axioms erdos1011_relabel_rich
#print axioms erdos1011_relabel_encode
#print axioms erdos1011_encode_full_iff
#print axioms erdos1011_relabel_map_univ_iff
