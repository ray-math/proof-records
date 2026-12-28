import ProofLab.Erdos1011PricingLPSparse
namespace ProofLab.Erdos1011N41

theorem colouring_append {s : Nat} {c : List Nat} {x : Nat}
    (hc : c ∈ erdos1011ColouringLists s) (hx : x ∈ [0,1,2]) :
    c ++ [x] ∈ erdos1011ColouringLists (s+1) := by
  simp only [erdos1011ColouringLists]
  exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨x,hx,rfl⟩⟩

theorem cover_colour_mem (s ell R k : Nat) (U : List Nat) (cand : List (Nat × Nat))
    (Fs : List Nat) (col : List Nat) (row : Erdos1011Row)
    (hc : col ∈ erdos1011ColouringLists s)
    (hr : (fun col : List Nat => 
      let properCycle := (List.range ell).all fun i =>
          col[i]! != col[if i + 1 < ell then i + 1 else 0]!
        let canonical := ([[0, 1, 2], [0, 2, 1], [1, 0, 2],
            [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
          fun perm =>
            decide (col ≤ col.map (fun c => perm[c]!))
        if properCycle && canonical then
          let rainbow := U.filter
            (fun I => erdos1011IsRainbowMask s I col)
          if rainbow.isEmpty then none
          else
            let sub := rainbow.filter (fun I => I &&& ((2 ^ s - 1) ^^^ R) = 0)
            some ⟨(rainbow.filterMap (fun I =>
                  if I &&& ((2 ^ s - 1) ^^^ R) = 0 then none
                  else some (1124 + I, (-1 : Int)))) ++
                (cand.filter (fun e =>
                  col[e.1]! == col[e.2]!)).map
                  (fun e => (10 * e.1 + e.2, (-1 : Int))) ++
                sub.map (fun I => (100 + I, (1 : Int))),
              none, some ((sub.length : Int) - 1)⟩
        else none) col = some row) :
    row ∈ erdos1011LPCoverRows s ell R (k+2) U cand Fs := by
  unfold erdos1011LPCoverRows
  simp only [List.mem_cons,List.mem_append]
  repeat' first | apply Or.inr
  apply List.mem_filterMap.mpr
  exact ⟨col,hc,hr⟩

theorem cover_into_rows (s ell alpha allow emax ext R J k : Nat) (row : Erdos1011Row)
    (h : row ∈ erdos1011LPCoverRows s ell R (k+2) (erdos1011CapUniverse s ell alpha) (erdos1011CandPairs s ell) (erdos1011CoverCandidates s ell alpha R)) :
    row ∈ erdos1011LPRows s ell alpha allow emax ext R J (k+2) := by
  unfold erdos1011LPRows
  simp only [List.mem_append]
  exact Or.inr h

#print axioms colouring_append
#print axioms cover_colour_mem
#print axioms cover_into_rows
end ProofLab.Erdos1011N41
