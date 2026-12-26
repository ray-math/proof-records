import ProofLab.Erdos1011LPGraphConditions
import ProofLab.Erdos1011LPOutsideCover

/- Turn literal colouring lists into Fin 3 colourings, and transport
   a rainbow support set back to the mask constraints. -/

theorem erdos1011_lp_colouring_spec {s : Nat} {col : List Nat}
    (hcol : col ∈ erdos1011ColouringLists s) :
    col.length = s ∧ ∀ d ∈ col, d < 3 := by
  induction s generalizing col with
  | zero =>
    simp [erdos1011ColouringLists] at hcol
    subst col
    simp
  | succ s ih =>
    unfold erdos1011ColouringLists at hcol
    obtain ⟨c,hc,hs⟩ := List.mem_flatMap.mp hcol
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hs
    obtain ⟨hlen,hval⟩ := ih hc
    refine ⟨by simp [hlen],?_⟩
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hval x hx
    · simp at hx
      subst x
      simp at hd
      omega

def erdos1011LPColour {s : Nat} {col : List Nat}
    (hcol : col ∈ erdos1011ColouringLists s) (v : Fin s) : Fin 3 :=
  ⟨col[v.val]!, by
    have h := erdos1011_lp_colouring_spec hcol
    have hv : v.val < col.length := by omega
    rw [getElem!_pos col v.val hv]
    exact h.2 _ (List.getElem_mem hv)⟩

theorem erdos1011_lp_rainbow_mask_of_rainbow {s : Nat} {col : List Nat}
    (hcol : col ∈ erdos1011ColouringLists s) {I : Finset (Fin s)}
    (hr : Erdos1011Rainbow (erdos1011LPColour hcol) I) :
    erdos1011IsRainbowMask s (erdos1011Encode s I) col = true := by
  unfold erdos1011IsRainbowMask
  apply List.all_eq_true.mpr
  intro d hd
  have hd' : d < 3 := by simp at hd; omega
  obtain ⟨v,hv,hc⟩ := hr ⟨d,hd'⟩
  apply List.any_eq_true.mpr
  refine ⟨v.val,List.mem_range.mpr v.isLt,?_⟩
  have hbit := erdos1011_testBit_encode I v
  rw [show (decide (v ∈ I) : Bool) = true by simp [hv]] at hbit
  have hc' : col[v.val]! = d := congrArg Fin.val hc
  simp [hbit,hc']

theorem erdos1011_lp_graphEdge_true_of_adj {s ell : Nat}
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj] {i j : Fin s}
    (hadj : K.Adj i j) (hclose : ¬ (i.val = 0 ∧ j.val = ell - 1)) :
    erdos1011LPGraphEdge ell K i.val j.val = true := by
  simp [erdos1011LPGraphEdge,hclose,i.isLt,j.isLt,hadj]

theorem erdos1011_lp_proper_colouring {s ell : Nat}
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj] {col : List Nat}
    (hcol : col ∈ erdos1011ColouringLists s)
    (hcycle : ((List.range ell).all (fun i =>
      col[i]! != col[if i + 1 < ell then i + 1 else 0]!)) = true)
    (hzero : ((erdos1011CandPairs s ell).filter (fun e =>
      col[e.1]! == col[e.2]!)).countP
        (fun e => erdos1011LPGraphEdge ell K e.1 e.2) = 0) :
    ∀ i j : Fin s, K.Adj i j → erdos1011LPColour hcol i ≠ erdos1011LPColour hcol j := by
  have hordered : ∀ i j : Fin s, i.val < j.val → K.Adj i j →
      col[i.val]! ≠ col[j.val]! := by
    intro i j hij hadj hsame
    by_cases hC : erdos1011IsCyclePair ell i.val j.val = true
    · obtain ⟨hjell,hsucc⟩ := erdos1011_lp_cyclePair_ordered hij hC
      have h := List.all_eq_true.mp hcycle i.val (List.mem_range.mpr (by omega))
      rw [if_pos (by omega),← hsucc,hsame] at h
      simp at h
    · have hCf : erdos1011IsCyclePair ell i.val j.val = false := by
        cases h' : erdos1011IsCyclePair ell i.val j.val <;> simp_all
      by_cases hclose : i.val = 0 ∧ j.val = ell - 1
      · have hjell : j.val < ell := by omega
        have h := List.all_eq_true.mp hcycle j.val (List.mem_range.mpr hjell)
        rw [if_neg (by omega),← hclose.1,hsame] at h
        simp at h
      · have hmem := erdos1011_lp_mem_candPairs_of hij j.isLt hCf
        have hf : (i.val,j.val) ∈ (erdos1011CandPairs s ell).filter
            (fun e => col[e.1]! == col[e.2]!) :=
          List.mem_filter.mpr ⟨hmem,by simp [hsame]⟩
        have hE := erdos1011_lp_graphEdge_true_of_adj hadj hclose
        have hpos := erdos1011_countP_pos_of_mem (p := fun e => erdos1011LPGraphEdge ell K e.1 e.2) hf hE
        omega
  intro i j hadj heq
  have hval : col[i.val]! = col[j.val]! := congrArg Fin.val heq
  have hne := K.ne_of_adj hadj
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hordered i j hij hadj hval
  · exact hordered j i hji hadj.symm hval.symm

#print axioms erdos1011_lp_rainbow_mask_of_rainbow
#print axioms erdos1011_lp_proper_colouring
