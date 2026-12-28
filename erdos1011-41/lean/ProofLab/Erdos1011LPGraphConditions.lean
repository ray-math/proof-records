import ProofLab.Erdos1011LPGraphUniverse

/- Elementary labelled-graph premises of the bounded ordinary LP system. -/

theorem erdos1011_lp_mem_candPairs_of {s ell i j : Nat}
    (hij : i < j) (hj : j < s)
    (hcyc : erdos1011IsCyclePair ell i j = false) :
    (i,j) ∈ erdos1011CandPairs s ell := by
  unfold erdos1011CandPairs
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨j,List.mem_range.mpr hj,?_⟩
  simp [hij,hcyc]

theorem erdos1011_lp_cyclePair_ordered {ell i j : Nat} (hij : i < j)
    (h : erdos1011IsCyclePair ell i j = true) :
    j < ell ∧ j = i + 1 := by
  unfold erdos1011IsCyclePair at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  rcases h with ⟨hj,h | h⟩
  · exact ⟨hj,h⟩
  · omega

theorem erdos1011_lp_graph_pair_adj {s ell i j : Nat}
    (hell : 2 ≤ ell) (hij : i < j) (hj : j < s)
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    (hcyc : Erdos1011.cycleGraph s ell ≤ K)
    (h : erdos1011IsCyclePair ell i j = true ∨
      erdos1011LPGraphEdge ell K i j = true) :
    K.Adj ⟨i,by omega⟩ ⟨j,hj⟩ := by
  rcases h with h | h
  · obtain ⟨hjell,rfl⟩ := erdos1011_lp_cyclePair_ordered hij h
    have hiell : i < ell := by omega
    have h' := erdos1011_lp_cycle_adj hell hiell hcyc
      (by omega : i < s)
      (by simp [hjell]; omega : (if i+1<ell then i+1 else 0)<s)
    simpa [hjell] using h'
  · exact erdos1011_lp_graphEdge_adj (by omega) hj h

theorem erdos1011_lp_graph_triangle_rows {s ell : Nat} (hell : 2 ≤ ell)
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph s ell ≤ K) :
    ∀ a b c : Nat, a < b → b < c → c < s →
      (([(a, b), (a, c), (b, c)].filter (fun e =>
          !erdos1011IsCyclePair ell e.1 e.2)).countP
            (fun e => erdos1011LPGraphEdge ell K e.1 e.2) : Int) ≤
        2 - ([(a, b), (a, c), (b, c)].countP
          (fun e => erdos1011IsCyclePair ell e.1 e.2) : Int) := by
  intro a b c hab hbc hc
  have hnot : ¬ ((erdos1011IsCyclePair ell a b = true ∨ erdos1011LPGraphEdge ell K a b = true) ∧
      (erdos1011IsCyclePair ell a c = true ∨ erdos1011LPGraphEdge ell K a c = true) ∧
      (erdos1011IsCyclePair ell b c = true ∨ erdos1011LPGraphEdge ell K b c = true)) := by
    rintro ⟨h1,h2,h3⟩
    exact htri _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨
      erdos1011_lp_graph_pair_adj hell hab (by omega) hcyc h1,
      erdos1011_lp_graph_pair_adj hell (by omega) hc hcyc h2,
      erdos1011_lp_graph_pair_adj hell hbc hc hcyc h3⟩)
  cases c1 : erdos1011IsCyclePair ell a b <;>
    cases c2 : erdos1011IsCyclePair ell a c <;>
    cases c3 : erdos1011IsCyclePair ell b c <;>
    cases e1 : erdos1011LPGraphEdge ell K a b <;>
    cases e2 : erdos1011LPGraphEdge ell K a c <;>
    cases e3 : erdos1011LPGraphEdge ell K b c <;>
    simp [List.countP_cons,List.filter_cons,c1,c2,c3,e1,e2,e3] at hnot ⊢

theorem erdos1011_lp_graph_alpha_rows {s ell alpha : Nat}
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    (hw : ∀ m, m < 2 ^ s → erdos1011Weight16 m = (erdos1011Decode s m).card)
    (hcap : ∀ I : Finset (Fin s), K.IsIndepSet (I : Set (Fin s)) → I.card ≤ alpha) :
    ∀ S : Nat, S < 2 ^ s → erdos1011Weight16 S = alpha + 1 →
      (∀ i : Nat, i < ell →
        ¬ (S.testBit i ∧ S.testBit (if i + 1 < ell then i + 1 else 0))) →
      1 ≤ (((erdos1011CandPairs s ell).filter (fun e =>
          S.testBit e.1 && S.testBit e.2)).countP
            (fun e => erdos1011LPGraphEdge ell K e.1 e.2) : Int) := by
  intro S hS hweight hcycle
  by_contra h
  have hcount : ((erdos1011CandPairs s ell).filter (fun e =>
    S.testBit e.1 && S.testBit e.2)).countP
      (fun e => erdos1011LPGraphEdge ell K e.1 e.2) = 0 := by omega
  have hn : ∀ i j : Fin s, i.val < j.val → i ∈ erdos1011Decode s S →
      j ∈ erdos1011Decode s S → ¬K.Adj i j := by
    intro i j hij hi hj hadj
    have hi' : S.testBit i.val = true := by rwa [erdos1011_mem_decode] at hi
    have hj' : S.testBit j.val = true := by rwa [erdos1011_mem_decode] at hj
    by_cases hC : erdos1011IsCyclePair ell i.val j.val = true
    · obtain ⟨hjell,hsucc⟩ := erdos1011_lp_cyclePair_ordered hij hC
      apply hcycle i.val (by omega)
      refine ⟨hi',?_⟩
      rw [if_pos (by omega),← hsucc]
      exact hj'
    · have hCf : erdos1011IsCyclePair ell i.val j.val = false := by
        cases hh : erdos1011IsCyclePair ell i.val j.val <;> simp_all
      by_cases hclose : i.val = 0 ∧ j.val = ell-1
      · have hjell : j.val < ell := by omega
        apply hcycle j.val hjell
        refine ⟨hj',?_⟩
        rw [if_neg (by omega),← hclose.1]
        exact hi'
      · have hmem := erdos1011_lp_mem_candPairs_of hij j.isLt hCf
        have hfilter : (i.val,j.val) ∈ (erdos1011CandPairs s ell).filter
            (fun e => S.testBit e.1 && S.testBit e.2) :=
          List.mem_filter.mpr ⟨hmem,by simp [hi',hj']⟩
        have hE : erdos1011LPGraphEdge ell K i.val j.val = true := by
          simp [erdos1011LPGraphEdge,hclose,i.isLt,j.isLt,hadj]
        have hpos := erdos1011_countP_pos_of_mem (p := fun e => erdos1011LPGraphEdge ell K e.1 e.2) hfilter hE
        omega
  have hind : K.IsIndepSet (erdos1011Decode s S : Set (Fin s)) := by
    intro i hi j hj hne hadj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hn i j hlt hi hj hadj
    · exact hn j i hgt hj hi hadj.symm
  have hc := hcap (erdos1011Decode s S) hind
  rw [hw S hS] at hweight
  omega

theorem erdos1011_lp_graph_J_rows {s ell J : Nat}
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    (hJ : K.IsIndepSet (erdos1011Decode s J : Set (Fin s))) :
    ∀ e ∈ erdos1011CandPairs s ell,
      J.testBit e.1 → J.testBit e.2 → erdos1011LPGraphEdge ell K e.1 e.2 = false := by
  intro e he h1 h2
  have hp := erdos1011_mem_candPairs he
  have hi : e.1 < s := by omega
  have hj : e.2 < s := hp.2.1
  cases he' : erdos1011LPGraphEdge ell K e.1 e.2 with
  | false => rfl
  | true =>
    exfalso
    have hadj := erdos1011_lp_graphEdge_adj hi hj he'
    exact hJ (by change (⟨e.1,hi⟩ : Fin s) ∈ erdos1011Decode s J; exact erdos1011_mem_decode.mpr h1) (by change (⟨e.2,hj⟩ : Fin s) ∈ erdos1011Decode s J; exact erdos1011_mem_decode.mpr h2)
      (K.ne_of_adj hadj) hadj

#print axioms erdos1011_lp_graph_triangle_rows
#print axioms erdos1011_lp_graph_alpha_rows
#print axioms erdos1011_lp_graph_J_rows
