import ProofLab.Erdos1011S8EqSemanticAux
import ProofLab.Erdos1011S8EqSemanticGroups

theorem erdos1011_s8eqValuation_satisfies_rows_Pdom
    {ell alpha allow emax R J t W smax : Nat}
    (hell5 : 5 ≤ ell) (hell8 : ell ≤ 8)
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    (hedge : ((erdos1011CandPairs 8 ell).countP
        (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell)
    (hPU : ∀ I ∈ P, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hdom : ∀ J' ∈ B,
      erdos1011Weight16 J' ≤ erdos1011CrossCount P J')
    (hW : erdos1011Weight P ≤ W) :
    ∀ r ∈ erdos1011S8EqGroupPdom ell alpha allow R J W smax,
      r.Satisfies (erdos1011S8EqValuation ell E F A B P) ∧
        ∀ p ∈ r.coeffs, p.1 < 4096 := by
  intro r h
  have hUnodup := erdos1011_capUniverse_nodup 8 ell alpha
  have huniv : ∀ I ∈ erdos1011CapUniverse 8 ell alpha, I < 256 := by
    intro I hI
    have h := (erdos1011_mem_capUniverse hI).1
    omega
  have hmapP : ∀ (L : List Nat) (c : Nat → Int),
      (∀ I ∈ L, I < 256) →
      ((L.map fun I => (erdos1011S8EqPCode I, c I)).map
          fun p => p.2 *
            erdos1011S8EqValuation ell E F A B P p.1).sum =
        (L.map fun I =>
          c I * (if I ∈ P then (1 : Int) else 0)).sum :=
    fun L c hL => erdos1011_rowSum_map_code
      (fun I hI => erdos1011_s8eqValuation_p (hL I hI))
  have hfilterCard : ∀ (Fam : Finset Nat),
      (∀ I ∈ Fam, I ∈ erdos1011CapUniverse 8 ell alpha) →
      ∀ p : Nat → Bool,
      (((erdos1011CapUniverse 8 ell alpha).filter p).map
          fun I => if I ∈ Fam then (1 : Int) else 0).sum =
        ((Fam.filter fun I => p I = true).card : Int) :=
    fun Fam hFam p =>
      erdos1011_sum_filter_ind_card hUnodup hFam p
  unfold erdos1011S8EqGroupPdom at h
  dsimp only at h
  obtain ⟨K, hK, rfl⟩ := List.mem_map.mp h
  have hK256 := huniv K hK
  have hinter : ∀ I ∈ (erdos1011CapUniverse 8 ell alpha).filter
      (fun I => K &&& I != 0), I < 256 :=
    fun I hI => huniv I (List.mem_filter.mp hI).1
  constructor
  · apply erdos1011_row_satisfies_lo
    unfold erdos1011RowSum
    simp only []
    rw [erdos1011_rowSum_append, hmapP _ _ hinter]
    have h1 : (((erdos1011CapUniverse 8 ell alpha).filter
          (fun I => K &&& I != 0)).map
          fun I => (1 : Int) *
            (if I ∈ P then (1 : Int) else 0)) =
        (((erdos1011CapUniverse 8 ell alpha).filter
          (fun I => K &&& I != 0)).map
          fun I => if I ∈ P then (1 : Int) else 0) := by
      apply List.map_congr_left
      intro I _
      ring
    rw [h1, hfilterCard P hPU (fun I => K &&& I != 0)]
    simp only [List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [erdos1011_s8eqValuation_b hK256]
    have hcross : ((P.filter
          (fun I => (K &&& I != 0) = true)).card : Int) =
        (erdos1011CrossCount P K : Int) := by
      have hfiltereq : P.filter
            (fun I => (K &&& I != 0) = true) =
          P.filter (fun I => K &&& I != 0) :=
        Finset.filter_congr (fun I _ => by simp)
      unfold erdos1011CrossCount
      rw [hfiltereq]
    rw [hcross]
    by_cases hKB : K ∈ B
    · rw [if_pos hKB]
      have hdomK := hdom K hKB
      omega
    · rw [if_neg hKB]
      omega
  · intro p hp
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · apply erdos1011_codes_map_lt _ p hp
      intro I hI
      simp [erdos1011S8EqPCode]
      have := hinter I hI
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simp [erdos1011S8EqBCode]
      omega
