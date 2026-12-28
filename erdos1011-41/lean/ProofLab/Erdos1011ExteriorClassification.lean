import ProofLab.Erdos1011LPExterior
import CycleIncidence

/- Large independent sets force exterior edge restrictions. -/
theorem erdos1011_outside_sdiff_card {s ell : Nat} (hell : 2 ≤ ell) (hle : ell ≤ s)
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    (hcyc : Erdos1011.cycleGraph s ell ≤ K)
    {J : Finset (Fin s)} (hind : K.IsIndepSet (J : Set (Fin s))) :
    ((Erdos1011.Extension.cycleVertices hle)ᶜ \ J).card + J.card ≤ s - ell + ell/2 := by
  classical
  let C := Erdos1011.Extension.cycleVertices hle
  let B := Cᶜ
  have hcard : B.card = s - ell := by simp [B,C,Erdos1011.Extension.cycleVertices,Finset.card_compl]
  have hi := Erdos1011.Extension.cycle_intersection_card_le hell hle K hcyc J hind
  have h1 := Finset.card_sdiff_add_card_inter B J
  have h2 := Finset.card_sdiff_add_card_inter J C
  rw [Finset.sdiff_eq_inter_compl J C,Finset.inter_comm J Cᶜ] at h2
  change (J ∩ C).card ≤ ell/2 at hi
  change (B \ J).card + (B ∩ J).card = B.card at h1
  change (B ∩ J).card + (J ∩ C).card = J.card at h2
  change (B \ J).card + J.card ≤ s-ell+ell/2
  omega

theorem erdos1011_cycleVertices_mem {s ell : Nat} (hle : ell ≤ s) (v : Fin s) :
    v ∈ Erdos1011.Extension.cycleVertices hle ↔ v.val < ell := by
  unfold Erdos1011.Extension.cycleVertices
  simp only [Finset.mem_map,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,rfl⟩
    exact a.isLt
  · intro hv
    exact ⟨⟨v.val,hv⟩,Fin.ext rfl⟩

theorem erdos1011_large_indep_exterior_edgeless {s ell : Nat}
    (hell : 2 ≤ ell) (hle : ell ≤ s)
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    (hcyc : Erdos1011.cycleGraph s ell ≤ K)
    {J : Finset (Fin s)} (hind : K.IsIndepSet (J : Set (Fin s)))
    (hlarge : s-ell+ell/2 ≤ J.card) : Erdos1011ExteriorEdgeless ell K := by
  classical
  have h := erdos1011_outside_sdiff_card hell hle hcyc hind
  have hzero : ((Erdos1011.Extension.cycleVertices hle)ᶜ \ J).card = 0 := by omega
  have hin : ∀ v : Fin s, ell ≤ v.val → v ∈ J := by
    intro v hv
    by_contra hn
    have hm : v ∈ (Erdos1011.Extension.cycleVertices hle)ᶜ \ J := by
      simp only [Finset.mem_sdiff,Finset.mem_compl,erdos1011_cycleVertices_mem]
      exact ⟨by omega,hn⟩
    rw [Finset.card_eq_zero.mp hzero] at hm
    simpa using hm
  intro i j hi hj ha
  exact hind (hin i hi) (hin j hj) ha.ne ha

theorem erdos1011_large_indep_exterior_noMatching {s ell : Nat}
    (hell : 2 ≤ ell) (hle : ell ≤ s)
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    (hcyc : Erdos1011.cycleGraph s ell ≤ K)
    {J : Finset (Fin s)} (hind : K.IsIndepSet (J : Set (Fin s)))
    (hlarge : s-ell+ell/2 ≤ J.card+1) : Erdos1011ExteriorNoMatching ell K := by
  classical
  let D := (Erdos1011.Extension.cycleVertices hle)ᶜ \ J
  have h := erdos1011_outside_sdiff_card hell hle hcyc hind
  have hD : D.card ≤ 1 := by dsimp [D]; omega
  have hmem : ∀ v : Fin s, ell ≤ v.val → v ∉ J → v ∈ D := by
    intro v hv hn
    simp only [D,Finset.mem_sdiff,Finset.mem_compl,erdos1011_cycleVertices_mem]
    exact ⟨by omega,hn⟩
  intro i j k l hi hj hk hl hik hil hjk hjl ⟨ha,hb⟩
  have h1 : i ∈ D ∨ j ∈ D := by
    by_cases hI : i ∈ J
    · right
      apply hmem j hj
      intro hJ
      exact hind hI hJ ha.ne ha
    · exact Or.inl (hmem i hi hI)
  have h2 : k ∈ D ∨ l ∈ D := by
    by_cases hK : k ∈ J
    · right
      apply hmem l hl
      intro hL
      exact hind hK hL hb.ne hb
    · exact Or.inl (hmem k hk hK)
  rcases h1 with hiD | hjD <;> rcases h2 with hkD | hlD
  · exact hik (Finset.card_le_one.mp hD i hiD k hkD)
  · exact hil (Finset.card_le_one.mp hD i hiD l hlD)
  · exact hjk (Finset.card_le_one.mp hD j hjD k hkD)
  · exact hjl (Finset.card_le_one.mp hD j hjD l hlD)

theorem erdos1011_exterior_edgeless_incidence {s ell : Nat}
    (hell : 2 ≤ ell) (hle : ell ≤ s)
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph s ell ≤ K)
    (hext : Erdos1011ExteriorEdgeless ell K) :
    K.edgeFinset.card ≤ ell*(ell/2)/2 + (s-ell)*(ell/2) := by
  classical
  have hz : Erdos1011.adjPairCount K (Erdos1011.Extension.cycleVertices hle)ᶜ
        (Erdos1011.Extension.cycleVertices hle)ᶜ = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_compl,erdos1011_cycleVertices_mem] at hi hj
    exact ite_eq_right (hext i j (by omega) (by omega))
  have h := Erdos1011.Extension.edges_from_cycle_incidence hell hle K htri hcyc (k:=0) (by rw [hz])
  omega

#print axioms erdos1011_outside_sdiff_card
#print axioms erdos1011_cycleVertices_mem
#print axioms erdos1011_large_indep_exterior_edgeless
#print axioms erdos1011_large_indep_exterior_noMatching
#print axioms erdos1011_exterior_edgeless_incidence
