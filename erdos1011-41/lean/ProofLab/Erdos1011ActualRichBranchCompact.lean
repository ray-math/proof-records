import ProofLab.Erdos1011Exact4046
import ProofLab.Erdos1011RainbowSlack
import RainbowPull

open SimpleGraph

theorem erdos1011_actual_pulledB_coverage {n s : Nat}
    {H : SimpleGraph (Fin n)} {u v : Fin n}
    (hH : Erdos1011.HighExtremal 5 n H) (huv : H.Adj u v)
    (f : Fin s ↪ Fin n)
    (hr : Set.range f = Erdos1011.residualSet H u v) :
    ∀ i : Fin s, ∃ J ∈ Erdos1011.kernelPullSupportFamilyEmbedding f
        (Erdos1011.supportFamilyB H u v), i ∈ J := by
  classical
  intro i
  have hxres : f i ∈ Erdos1011.residualSet H u v := by
    rw [← hr]
    exact ⟨i, rfl⟩
  obtain ⟨hxu, hxv, hnotu, hnotv⟩ := hxres
  have hmax := Erdos1011.edge_maximal_of_edgeCount_max hH.1 hH.2
  obtain ⟨y, hyu, hyx⟩ := Erdos1011.common_neighbor_of_edge_maximal hmax
    (x := u) (y := f i) (fun h => hxu h.symm) hnotu
  have hyv : y ≠ v := fun h => hnotv (h ▸ hyx.symm)
  have hyB : y ∈ Erdos1011.edgeSideBSet H u v :=
    Erdos1011.mem_edgeSideBSet_iff.mpr ⟨hyu, hyv⟩
  have hxmem : f i ∈ Erdos1011.residualType H u v y :=
    ⟨hyx.symm, ⟨hxu, hxv, hnotu, hnotv⟩⟩
  have hS : Erdos1011.residualTypeFinset H u v y ∈
      Erdos1011.supportFamilyB H u v :=
    Erdos1011.mem_supportFamilyB_iff.mpr
      ⟨y, Erdos1011.mem_nonemptyBTypeVertices_iff.mpr
        ⟨hyB, ⟨f i, hxmem⟩⟩, rfl⟩
  refine ⟨(Erdos1011.residualTypeFinset H u v y).preimage f
      f.injective.injOn,
    Finset.mem_image.mpr ⟨_, hS, rfl⟩, ?_⟩
  rw [Finset.mem_preimage, Erdos1011.mem_residualTypeFinset_iff]
  exact hxmem

theorem erdos1011_actual_comap_card_eq_induce_card {n s : Nat}
    {H : SimpleGraph (Fin n)} {u v : Fin n} (f : Fin s ↪ Fin n)
    (hr : Set.range f = Erdos1011.residualSet H u v)
    [DecidableRel H.Adj] :
    (H.comap f).edgeFinset.card =
      (H.induce (Erdos1011.residualFinset H u v :
        Set (Fin n))).edgeFinset.card := by
  classical
  have iso : H.comap f ≃g H.induce (Set.range f) :=
    (Embedding.comap f H).isoInduceRange
  have eq : Set.range f =
      (Erdos1011.residualFinset H u v : Set (Fin n)) :=
    hr.trans (Set.ext fun _ => Erdos1011.mem_residualFinset_iff.symm)
  rw [eq] at iso
  exact iso.card_edgeFinset_eq



/- Actual pulled A/B coverage and rich-family data are not arbitrary
   assumptions. They follow from the extremal five-chromatic graph. -/
theorem erdos1011_pulledA_coverage {n s : Nat}
    {H : SimpleGraph (Fin n)} {u v : Fin n}
    (hH : Erdos1011.HighExtremal 5 n H) (huv : H.Adj u v)
    (f : Fin s ↪ Fin n)
    (hr : Set.range f = Erdos1011.residualSet H u v) :
    ∀ i : Fin s, ∃ J ∈ Erdos1011.kernelPullSupportFamilyEmbedding f
        (Erdos1011.supportFamilyA H u v), i ∈ J := by
  rw [Erdos1011.supportFamilyA_swap_eq_supportFamilyB H v u]
  exact erdos1011_actual_pulledB_coverage hH huv.symm f
    (hr.trans (Erdos1011.residualSet_swap H u v).symm)

theorem erdos1011_actual_pulled_rich {n s : Nat}
    {H : SimpleGraph (Fin n)} {u v : Fin n}
    (hH : Erdos1011.HighExtremal 5 n H) (huv : H.Adj u v)
    (f : Fin s ↪ Fin n)
    (hr : Set.range f = Erdos1011.residualSet H u v) :
    (∀ c : Fin s → Fin 3, (∀ i j, (H.comap f).Adj i j → c i ≠ c j) →
      ∃ I ∈ Erdos1011.kernelPullSupportFamilyEmbedding f (Erdos1011.supportFamilyA H u v),
        Erdos1011Rainbow c I) ∧
    (∀ c : Fin s → Fin 3, (∀ i j, (H.comap f).Adj i j → c i ≠ c j) →
      ∃ I ∈ Erdos1011.kernelPullSupportFamilyEmbedding f (Erdos1011.supportFamilyB H u v),
        Erdos1011Rainbow c I) := by
  constructor
  · intro c hc
    exact Erdos1011.Extension.rich_pull_A hH.1 huv f hr (H.comap f)
      (fun i j => Iff.rfl) (SimpleGraph.Coloring.mk c (fun {i j} hij => hc i j hij))
  · intro c hc
    exact Erdos1011.Extension.rich_pull_B hH.1 huv f hr (H.comap f)
      (fun i j => Iff.rfl) (SimpleGraph.Coloring.mk c (fun {i j} hij => hc i j hij))

theorem erdos1011_branchBound_of_actual_rich_of_hemax
    {n s q hemax : Nat}
    (hq : (n - s) ^ 2 / 4 + q ≤ (n - 6) ^ 2 / 4 + 5)
    (hhemax : ∀ {H : SimpleGraph (Fin n)} {u v : Fin n}
      [DecidableRel H.Adj],
      Erdos1011.HighExtremal 5 n H → H.Adj u v →
      (Erdos1011.residualSet H u v).ncard = s →
      (H.induce (Erdos1011.residualFinset H u v : Set (Fin n))).edgeFinset.card ≤ hemax)
    (h : ∀ {H : SimpleGraph (Fin n)} {u v : Fin n},
      Erdos1011.HighExtremal 5 n H → H.Adj u v →
      (∀ K a b, (K, (a, b)) ∈ Erdos1011.HighExtremalEdgePairs 5 n →
        Erdos1011.degreeSumPair (K, (a, b)) ≤ Erdos1011.degreeSumPair (H, (u, v))) →
      Erdos1011.DistinctSupportsOn H u v (Erdos1011.edgeSideASet H u v) →
      Erdos1011.DistinctSupportsOn H u v (Erdos1011.edgeSideBSet H u v) →
      (Erdos1011.residualSet H u v).ncard = s →
      ∀ [DecidableRel H.Adj], ∃ f : Fin s ↪ Fin n,
        Set.range f = Erdos1011.residualSet H u v ∧
        ∀ A B : Finset (Finset (Fin s)),
          (∀ I ∈ A, I.Nonempty ∧ (H.comap f).IsIndepSet (I : Set (Fin s))) →
          (∀ I ∈ B, I.Nonempty ∧ (H.comap f).IsIndepSet (I : Set (Fin s))) →
          Erdos1011.DegreeCompatible A B →
          (∀ v : Fin s, ∃ J ∈ A, v ∈ J) →
          (∀ v : Fin s, ∃ J ∈ B, v ∈ J) →
          (∀ c : Fin s → Fin 3, (∀ i j, (H.comap f).Adj i j → c i ≠ c j) →
            ∃ I ∈ A, Erdos1011Rainbow c I) →
          (∀ c : Fin s → Fin 3, (∀ i j, (H.comap f).Adj i j → c i ≠ c j) →
            ∃ I ∈ B, Erdos1011Rainbow c I) →
          (H.comap f).edgeFinset.card ≤ hemax →
          (H.comap f).edgeFinset.card + Erdos1011.supportSurplus A B ≤ q) :
    Erdos1011.Five.ResidualBranchBound n s := by
  intro H u v hH huv hD hA hB hs
  classical
  obtain ⟨f, hr, hbound⟩ := h hH huv hD hA hB hs
  have compat := Erdos1011.degreeCompatible_of_degree_sum_max hH huv hD hA hB
  obtain ⟨hAi,hBi,hcompat,hsurEq⟩ :=
    Erdos1011.Extension.pulled_support_data H hH.1.1 f hr compat
  have hcovA := erdos1011_pulledA_coverage hH huv f hr
  have hcovB := erdos1011_actual_pulledB_coverage hH huv f hr
  obtain ⟨hrichA,hrichB⟩ := erdos1011_actual_pulled_rich hH huv f hr
  have heq := erdos1011_actual_comap_card_eq_induce_card f hr
  have hemax' : (H.comap f).edgeFinset.card ≤ hemax := by
    have hle := hhemax hH huv hs
    omega
  have hsum := hbound _ _ hAi hBi hcompat hcovA hcovB hrichA hrichB hemax'
  have bound := Erdos1011.upper_of_residual_terms hH huv hA hB
    (e := (H.induce (Erdos1011.residualFinset H u v : Set (Fin n))).edgeFinset.card)
    (q := q - (H.induce (Erdos1011.residualFinset H u v : Set (Fin n))).edgeFinset.card)
    le_rfl (by rw [hsurEq]; omega)
  rw [hs] at bound
  omega

#print axioms erdos1011_actual_pulledB_coverage
#print axioms erdos1011_actual_comap_card_eq_induce_card
#print axioms erdos1011_pulledA_coverage
#print axioms erdos1011_actual_pulled_rich
#print axioms erdos1011_branchBound_of_actual_rich_of_hemax
