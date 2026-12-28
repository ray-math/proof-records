import ProofLab.Erdos1011N41DirectColourRowMembership
namespace ProofLab.Erdos1011N41
def preColourRows (s ell alpha allow emax ext R J t : Nat) :
    List Erdos1011Row :=
  let cand := erdos1011CandPairs s ell
  let U := erdos1011CapUniverse s ell alpha
  let Fs := match t with
    | 0 => []
    | 1 => []
    | _ + 2 => erdos1011CoverCandidates s ell alpha R
  let code : Nat × Nat → Nat := fun e => 10 * e.1 + e.2
  let triRows := (List.range s).flatMap fun a =>
    (List.range s).flatMap fun b =>
      (List.range s).filterMap fun c =>
        if a < b && b < c then
          let pairs := [(a, b), (a, c), (b, c)]
          let coeffs := pairs.filterMap fun e =>
            if erdos1011IsCyclePair ell e.1 e.2 then none
            else some (code e, (1 : Int))
          let cycCnt := pairs.countP
            (fun e => erdos1011IsCyclePair ell e.1 e.2)
          some ⟨coeffs, none, some (2 - (cycCnt : Int))⟩
        else none
  let alphaRows := (List.range (2 ^ s)).filterMap fun S =>
    if erdos1011Weight16 S = alpha + 1 &&
        (List.range ell).all (fun i =>
          !(S.testBit i &&
            S.testBit (if i + 1 < ell then i + 1 else 0))) then
      some ⟨(cand.filter (fun e =>
              S.testBit e.1 && S.testBit e.2)).map
            (fun e => (code e, (-1 : Int))), none, some (-1)⟩
    else none
  let ecountRow : Erdos1011Row :=
    ⟨cand.map (fun e => (code e, (1 : Int))), none,
      some ((emax : Int) - ell)⟩
  let extRows : List Erdos1011Row :=
    if ext = 1 then
      (cand.filter (fun e => ell ≤ e.1)).map fun e =>
        ⟨[(code e, (1 : Int))], none, some 0⟩
    else if ext = 2 then
      let extpairs := cand.filter (fun e => ell ≤ e.1)
      extpairs.flatMap fun e =>
        extpairs.filterMap fun f =>
          if e.1 < f.1 && e.1 ≠ f.1 && e.1 ≠ f.2 &&
              e.2 ≠ f.1 && e.2 ≠ f.2 then
            some ⟨[(code e, (1 : Int)), (code f, (1 : Int))],
              none, some 1⟩
          else none
    else []
  let kRows := U.flatMap fun I =>
    let opts := cand.filter (fun e =>
      I.testBit e.1 && I.testBit e.2)
    ⟨(100 + I, (1 : Int)) ::
        opts.map (fun e => (code e, (-1 : Int))), none, some 0⟩ ::
      opts.map (fun e =>
        ⟨[(code e, (1 : Int)), (100 + I, (-1 : Int))],
          none, some 0⟩)
  let priceRows := (List.range 11).flatMap fun a =>
    (List.range 21).map fun b =>
      let total := (U.map (erdos1011Residue R J a b)).sum
      let base := erdos1011Weight16 J *
        (b + a * erdos1011Weight16 (erdos1011Outside R J))
      let rhs : Int := (base : Int) + total + 2 * ell -
        (2 * allow + 2 * t)
      ⟨(U.filterMap (fun I =>
          let ex := erdos1011Residue R J a b I
          if ex = 0 then none
          else some (100 + I, (ex : Int)))) ++
        cand.map (fun e => (code e, (-2 : Int))),
        none, some rhs⟩
  let jRows := (cand.filter (fun e =>
    J.testBit e.1 && J.testBit e.2)).map fun e =>
      ⟨[(code e, (1 : Int))], none, some 0⟩
  let closeRow : Erdos1011Row :=
    ⟨[(ell - 1, (1 : Int))], none, some 0⟩
  triRows ++ alphaRows ++ [ecountRow] ++ extRows ++ kRows ++
    priceRows ++ jRows ++ [closeRow]
theorem pre_into_rows (s ell alpha allow emax ext R J t : Nat) (row : Erdos1011Row)
  (h : row ∈ preColourRows s ell alpha allow emax ext R J t) :
  row ∈ erdos1011LPRows s ell alpha allow emax ext R J t := by
  unfold preColourRows at h
  unfold erdos1011LPRows
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h)))

theorem rainbow_colour_mem (s ell : Nat) (U : List Nat) (cand : List (Nat × Nat))
  (col : List Nat) (row : Erdos1011Row)
  (hc : col ∈ erdos1011ColouringLists s)
  (hr : (fun col : List Nat => let properCycle := (List.range ell).all fun i =>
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
        some ⟨(cand.filter (fun e =>
              col[e.1]! == col[e.2]!)).map
              (fun e => (10 * e.1 + e.2, (-1 : Int))) ++
            rainbow.map (fun I => (100 + I, (1 : Int))),
          none, some ((rainbow.length : Int) - 1)⟩
    else none) col = some row) :
  row ∈ erdos1011LPRainbowRows s ell U cand := by
  unfold erdos1011LPRainbowRows
  apply List.mem_filterMap.mpr
  exact ⟨col,hc,hr⟩

theorem rainbow_into_rows (s ell alpha allow emax ext R J t : Nat) (row : Erdos1011Row)
  (h : row ∈ erdos1011LPRainbowRows s ell (erdos1011CapUniverse s ell alpha) (erdos1011CandPairs s ell)) :
  row ∈ erdos1011LPRows s ell alpha allow emax ext R J t := by
  unfold erdos1011LPRows
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h)))

#print axioms pre_into_rows
#print axioms rainbow_colour_mem
#print axioms rainbow_into_rows
end ProofLab.Erdos1011N41
