import ProofLab.Erdos1011LPGraphConditions

/- Count unordered graph edges by their unique increasing pair. -/
def erdos1011LPAllOrderedPairs (s : Nat) : List (Nat × Nat) :=
  ((List.range s).product (List.range s)).filter (fun p => p.1 < p.2)

def erdos1011LPGraphAdj {s : Nat} (K : SimpleGraph (Fin s)) [DecidableRel K.Adj]
    (p : Nat × Nat) : Bool :=
  if hi : p.1 < s then
    if hj : p.2 < s then decide (K.Adj ⟨p.1,hi⟩ ⟨p.2,hj⟩) else false
  else false

theorem erdos1011_lp_allPairs_mem {s : Nat} {p : Nat × Nat} :
    p ∈ erdos1011LPAllOrderedPairs s ↔ p.1 < p.2 ∧ p.2 < s := by
  obtain ⟨i,j⟩ := p
  unfold erdos1011LPAllOrderedPairs
  simp only [List.mem_filter,decide_eq_true_eq]
  change ((i,j) ∈ (List.range s) ×ˢ (List.range s) ∧ i < j) ↔ i < j ∧ j < s
  simp only [List.mem_product,List.mem_range]
  omega

theorem erdos1011_lp_edge_count {s : Nat}
    (K : SimpleGraph (Fin s)) [DecidableRel K.Adj] :
    (erdos1011LPAllOrderedPairs s).countP (erdos1011LPGraphAdj K) =
      K.edgeFinset.card := by
  classical
  let L := (erdos1011LPAllOrderedPairs s).filter (erdos1011LPGraphAdj K)
  have hN : L.Nodup := ((List.nodup_range.product List.nodup_range).filter _).filter _
  let f : Nat × Nat → Sym2 Nat := fun p => s(p.1,p.2)
  let g : Sym2 (Fin s) → Sym2 Nat := Sym2.map Fin.val
  have hf : Set.InjOn f (L.toFinset : Set (Nat × Nat)) := by
    intro p hp q hq hh
    have hp' := erdos1011_lp_allPairs_mem.mp (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
    have hq' := erdos1011_lp_allPairs_mem.mp (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
    rcases Sym2.eq_iff.mp hh with h | h
    · exact Prod.ext h.1 h.2
    · omega
  have hg : Function.Injective g := by
    intro p q hh
    induction p using Sym2.inductionOn with
    | mk a b =>
      induction q using Sym2.inductionOn with
      | mk c d =>
        change s(a.val,b.val) = s(c.val,d.val) at hh
        rcases Sym2.eq_iff.mp hh with h | h
        · rw [Fin.ext h.1,Fin.ext h.2]
        · rw [Fin.ext h.1,Fin.ext h.2,Sym2.eq_swap]
  have himage : L.toFinset.image f = K.edgeFinset.image g := by
    ext e
    constructor
    · intro he
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hp,ha⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
      have hpr := erdos1011_lp_allPairs_mem.mp hp
      have hi : p.1 < s := by omega
      have hj : p.2 < s := hpr.2
      have hadj : K.Adj ⟨p.1,hi⟩ ⟨p.2,hj⟩ := by
        simpa [erdos1011LPGraphAdj,hi,hj] using ha
      exact Finset.mem_image.mpr ⟨s((⟨p.1,hi⟩ : Fin s),(⟨p.2,hj⟩ : Fin s)),
        by simpa only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet] using hadj,rfl⟩
    · intro he
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
      induction p using Sym2.inductionOn with
      | mk i j =>
        have hadj : K.Adj i j := by
          simpa only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet] using hp
        rcases lt_or_gt_of_ne (K.ne_of_adj hadj) with hij | hji
        · refine Finset.mem_image.mpr ⟨(i.val,j.val),?_ ,rfl⟩
          apply List.mem_toFinset.mpr
          apply List.mem_filter.mpr
          exact ⟨erdos1011_lp_allPairs_mem.mpr ⟨hij,j.isLt⟩,
            by simp [erdos1011LPGraphAdj,i.isLt,j.isLt,hadj]⟩
        · refine Finset.mem_image.mpr ⟨(j.val,i.val),?_,?_⟩
          · apply List.mem_toFinset.mpr
            apply List.mem_filter.mpr
            exact ⟨erdos1011_lp_allPairs_mem.mpr ⟨hji,i.isLt⟩,
              by simp [erdos1011LPGraphAdj,i.isLt,j.isLt,hadj.symm]⟩
          · exact Sym2.eq_swap
  rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup hN,
    ← Finset.card_image_of_injOn hf,himage,Finset.card_image_of_injective _ hg]

def erdos1011LPCycleOrderedPairs (ell : Nat) : List (Nat × Nat) :=
  ((List.range (ell-1)).map (fun i => (i,i+1))) ++ [(0,ell-1)]

def erdos1011LPNonCloseCand (s ell : Nat) : List (Nat × Nat) :=
  (erdos1011CandPairs s ell).filter (fun p =>
    !(p.1 = 0 && p.2 = ell - 1))

theorem erdos1011_lp_graphAdj_cycle_count {s ell : Nat} (hell : 2 ≤ ell) (hells : ell ≤ s)
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    (hcyc : Erdos1011.cycleGraph s ell ≤ K) :
    (erdos1011LPCycleOrderedPairs ell).countP (erdos1011LPGraphAdj K) = ell := by
  have hlen : (erdos1011LPCycleOrderedPairs ell).length = ell := by
    simp [erdos1011LPCycleOrderedPairs]
    omega
  conv_rhs => rw [← hlen]
  rw [List.countP_eq_length]
  intro p hp
  unfold erdos1011LPCycleOrderedPairs at hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have hiell : i+1<ell := by have := List.mem_range.mp hi; omega
    have hi' : i < s := by omega
    have hj' : i+1 < s := by omega
    have hadj := erdos1011_lp_cycle_adj hell (by omega : i < ell) hcyc
      hi' (by simp [hiell]; omega : (if i+1<ell then i+1 else 0)<s)
    simp [erdos1011LPGraphAdj,hi',hj',hiell] at hadj ⊢
    exact hadj
  · simp at hp
    subst p
    have hl : ell-1 < s := by omega
    have hz : 0 < s := by omega
    have hnot : ¬ ell-1+1 < ell := by omega
    have h := erdos1011_lp_cycle_adj hell (by omega : ell-1 < ell) hcyc
      hl (by simp [hnot]; omega : (if ell-1+1<ell then ell-1+1 else 0)<s)
    simp [hnot] at h
    simp [erdos1011LPGraphAdj,hz,hl,h.symm]

theorem erdos1011_lp_nonClose_count {s ell : Nat}
    (K : SimpleGraph (Fin s)) [DecidableRel K.Adj] :
    (erdos1011LPNonCloseCand s ell).countP (erdos1011LPGraphAdj K) =
      (erdos1011CandPairs s ell).countP (fun e => erdos1011LPGraphEdge ell K e.1 e.2) := by
  unfold erdos1011LPNonCloseCand
  rw [List.countP_filter]
  congr 1
  funext e
  by_cases hc : e.1 = 0 ∧ e.2 = ell-1
  · simp [hc,erdos1011LPGraphEdge]
  · have hbool : (decide (e.1 = 0) && decide (e.2 = ell-1)) = false := by
      simpa only [Bool.and_eq_false_iff, decide_eq_false_iff_not] using not_and_or.mp hc
    simp only [hbool,Bool.not_false,Bool.and_true,erdos1011LPGraphEdge,if_neg hc,erdos1011LPGraphAdj]

theorem erdos1011_lp_edge_count_of_partition {s ell : Nat}
    (hell : 2 ≤ ell) (hells : ell ≤ s)
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    (hcyc : Erdos1011.cycleGraph s ell ≤ K)
    (hpart : (erdos1011LPAllOrderedPairs s).Perm
      (erdos1011LPCycleOrderedPairs ell ++ erdos1011LPNonCloseCand s ell)) :
    ell + (erdos1011CandPairs s ell).countP
        (fun e => erdos1011LPGraphEdge ell K e.1 e.2) = K.edgeFinset.card := by
  rw [← erdos1011_lp_edge_count K, hpart.countP_eq, List.countP_append,
    erdos1011_lp_graphAdj_cycle_count hell hells hcyc, erdos1011_lp_nonClose_count]

#print axioms erdos1011_lp_edge_count_of_partition
