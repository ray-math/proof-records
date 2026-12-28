import ProofLab.Erdos1011S8EqRows

def erdos1011S8EqGroupAk (ell alpha allow R J W smax : Nat) : List Erdos1011Row :=
  let U := erdos1011CapUniverse 8 ell alpha
  let akRows : List Erdos1011Row := U.flatMap fun I =>
    [⟨[(erdos1011S8EqACode I, (1 : Int)), (100 + I, (1 : Int))],
        none, some 1⟩,
     ⟨[(erdos1011S8EqBCode I, (1 : Int)), (100 + I, (1 : Int))],
        none, some 1⟩]
  akRows

def erdos1011S8EqGroupDc (ell alpha allow R J W smax : Nat) : List Erdos1011Row :=
  let U := erdos1011CapUniverse 8 ell alpha
  let sz : Nat → Int := fun I => (erdos1011Weight16 I : Int)
  let inter : Nat → List Nat := fun I =>
    U.filter fun K => I &&& K != 0
  let dcRows : List Erdos1011Row := U.flatMap fun I =>
    [⟨(erdos1011S8EqACode I, sz I) ::
        (inter I).map (fun K => (erdos1011S8EqBCode K, (-1 : Int))),
        none, some 0⟩,
     ⟨(erdos1011S8EqBCode I, sz I) ::
        (inter I).map (fun K => (erdos1011S8EqACode K, (-1 : Int))),
        none, some 0⟩]
  dcRows

def erdos1011S8EqGroupCov (ell alpha allow R J W smax : Nat) : List Erdos1011Row :=
  let U := erdos1011CapUniverse 8 ell alpha
  let covRows : List Erdos1011Row := (List.range 8).flatMap fun v =>
    [⟨((U.filter fun I => I.testBit v).map
        fun I => (erdos1011S8EqACode I, (1 : Int))), some 1, none⟩,
     ⟨((U.filter fun I => I.testBit v).map
        fun I => (erdos1011S8EqBCode I, (1 : Int))), some 1, none⟩]
  covRows

def erdos1011S8EqGroupRain (ell alpha allow R J W smax : Nat) : List Erdos1011Row :=
  let U := erdos1011CapUniverse 8 ell alpha
  let cand := erdos1011CandPairs 8 ell
  let rainRows : List Erdos1011Row :=
    (erdos1011ColouringLists 8).flatMap fun col =>
      let properCycle := (List.range ell).all fun i =>
        col[i]! != col[if i + 1 < ell then i + 1 else 0]!
      let canonical := ([[0, 1, 2], [0, 2, 1], [1, 0, 2],
          [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
        fun perm =>
          decide (col ≤ col.map (fun c => perm[c]!))
      let rainbow := U.filter
        (fun I => erdos1011IsRainbowMask 8 I col)
      if properCycle && canonical && !rainbow.isEmpty then
        let mono := (cand.filter fun e =>
          col[e.1]! == col[e.2]!).map
            (fun e => (10 * e.1 + e.2, (1 : Int)))
        [⟨mono ++ rainbow.map
            (fun I => (erdos1011S8EqACode I, (1 : Int))),
            some 1, none⟩,
         ⟨mono ++ rainbow.map
            (fun I => (erdos1011S8EqBCode I, (1 : Int))),
            some 1, none⟩]
      else []
  rainRows

def erdos1011S8EqGroupPsub (ell alpha allow R J W smax : Nat) : List Erdos1011Row :=
  let U := erdos1011CapUniverse 8 ell alpha
  let psubRows : List Erdos1011Row := U.map fun I =>
    ⟨[(erdos1011S8EqPCode I, (1 : Int)),
      (erdos1011S8EqACode I, (-1 : Int))], none, some 0⟩
  psubRows

def erdos1011S8EqGroupPdom (ell alpha allow R J W smax : Nat) : List Erdos1011Row :=
  let U := erdos1011CapUniverse 8 ell alpha
  let sz : Nat → Int := fun I => (erdos1011Weight16 I : Int)
  let inter : Nat → List Nat := fun I =>
    U.filter fun K => I &&& K != 0
  let pdomRows : List Erdos1011Row := U.map fun K =>
    ⟨((inter K).map fun I => (erdos1011S8EqPCode I, (1 : Int))) ++
      [(erdos1011S8EqBCode K, -sz K)], some 0, none⟩
  pdomRows

def erdos1011S8EqGroupPmin (ell alpha allow R J W smax : Nat) : List Erdos1011Row :=
  let U := erdos1011CapUniverse 8 ell alpha
  let subR : Nat → Bool := fun K => K &&& ((2 ^ 8 - 1) ^^^ R) = 0
  let pminRows : List Erdos1011Row := U.map fun I =>
    ⟨((U.filter fun K => I &&& K != 0 && subR K).map
        fun K => (erdos1011S8EqBCode K, (1 : Int))) ++
      [(erdos1011S8EqPCode I, (-1 : Int))], some 0, none⟩
  pminRows

def erdos1011S8EqGroupBcov (ell alpha allow R J W smax : Nat) : List Erdos1011Row :=
  let U := erdos1011CapUniverse 8 ell alpha
  let subR : Nat → Bool := fun K => K &&& ((2 ^ 8 - 1) ^^^ R) = 0
  let bcovRows : List Erdos1011Row :=
    (List.range 8).filterMap fun v =>
      if R.testBit v then
        some ⟨((U.filter fun K => subR K && K.testBit v).map
          fun K => (erdos1011S8EqBCode K, (1 : Int))), some 1, none⟩
      else none
  bcovRows

def erdos1011S8EqGroupExc (ell alpha allow R J W smax : Nat) : List Erdos1011Row :=
  let U := erdos1011CapUniverse 8 ell alpha
  let M : Int := U.length
  let sz : Nat → Int := fun I => (erdos1011Weight16 I : Int)
  let inter : Nat → List Nat := fun I =>
    U.filter fun K => I &&& K != 0
  let subR : Nat → Bool := fun K => K &&& ((2 ^ 8 - 1) ^^^ R) = 0
  let excRows : List Erdos1011Row := U.flatMap fun K =>
    [⟨(erdos1011S8EqExcCode K, (1 : Int)) ::
        ((inter K).map fun I => (erdos1011S8EqPCode I, (-1 : Int))) ++
        [(erdos1011S8EqBCode K, -M)], some (-sz K - M), none⟩,
     ⟨(erdos1011S8EqExcCode K, (1 : Int)) ::
        ((inter K).map fun I => (erdos1011S8EqPCode I, (-1 : Int))) ++
        [(erdos1011S8EqBCode K, sz K + M)], none, some M⟩,
     ⟨[(erdos1011S8EqExcCode K, (1 : Int)),
       (erdos1011S8EqQCode K, -((max smax 1 : Nat) : Int))],
        none, some 0⟩,
     ⟨[(erdos1011S8EqQCode K, (1 : Int)),
       (erdos1011S8EqExcCode K, (-1 : Int))], none, some 0⟩,
     ⟨[(erdos1011S8EqQCode K, (1 : Int)),
       (erdos1011S8EqBCode K, (-1 : Int))], none, some 0⟩] ++
    (if subR K then []
     else [⟨[(erdos1011S8EqQCode K, (1 : Int)),
       (erdos1011S8EqBCode K, (-1 : Int))], some 0, none⟩])
  excRows

def erdos1011S8EqGroupQcov (ell alpha allow R J W smax : Nat) : List Erdos1011Row :=
  let U := erdos1011CapUniverse 8 ell alpha
  let qcovRows : List Erdos1011Row :=
    (List.range 8).filterMap fun v =>
      if R.testBit v then none
      else some ⟨((U.filter fun K => K.testBit v).map
        fun K => (erdos1011S8EqQCode K, (1 : Int))), some 1, none⟩
  qcovRows

def erdos1011S8EqGroupQcrit (ell alpha allow R J W smax : Nat) : List Erdos1011Row :=
  let U := erdos1011CapUniverse 8 ell alpha
  let cand := erdos1011CandPairs 8 ell
  let subR : Nat → Bool := fun K => K &&& ((2 ^ 8 - 1) ^^^ R) = 0
  let qcritRows : List Erdos1011Row :=
    (erdos1011ColouringLists 8).filterMap fun col =>
      let properCycle := (List.range ell).all fun i =>
        col[i]! != col[if i + 1 < ell then i + 1 else 0]!
      let canonical := ([[0, 1, 2], [0, 2, 1], [1, 0, 2],
          [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
        fun perm =>
          decide (col ≤ col.map (fun c => perm[c]!))
      let rainbow := U.filter
        (fun I => erdos1011IsRainbowMask 8 I col)
      if properCycle && canonical &&
          (rainbow.filter subR).isEmpty then
        some ⟨((cand.filter fun e =>
            col[e.1]! == col[e.2]!).map
              (fun e => (10 * e.1 + e.2, (1 : Int)))) ++
          rainbow.map (fun I => (erdos1011S8EqQCode I, (1 : Int))),
          some 1, none⟩
      else none
  qcritRows

def erdos1011S8EqGroupTail (ell alpha allow R J W smax : Nat) : List Erdos1011Row :=
  let U := erdos1011CapUniverse 8 ell alpha
  let cand := erdos1011CandPairs 8 ell
  let sz : Nat → Int := fun I => (erdos1011Weight16 I : Int)
  let surplusRow : Erdos1011Row :=
    ⟨(U.map fun I => (erdos1011S8EqPCode I, sz I)) ++
      (U.map fun K => (erdos1011S8EqExcCode K, (-1 : Int))) ++
      (cand.map fun e => (10 * e.1 + e.2, (1 : Int))),
      some ((allow : Int) + 1 - ell), none⟩
  let bJRow : Erdos1011Row :=
    ⟨[(erdos1011S8EqBCode J, (1 : Int))], some 1, some 1⟩
  let wcapRow : Erdos1011Row :=
    ⟨U.map (fun I => (erdos1011S8EqPCode I, sz I)),
      none, some (W : Int)⟩
  [surplusRow, bJRow, wcapRow]

def erdos1011S8EqGroupSingcap (ell alpha allow R J W smax : Nat) : List Erdos1011Row :=
  let U := erdos1011CapUniverse 8 ell alpha
  let sz : Nat → Int := fun I => (erdos1011Weight16 I : Int)
  let singcapRows : List Erdos1011Row :=
    (List.range 8).filterMap fun v =>
      if R.testBit v && !J.testBit v then
        some ⟨((U.filter fun I => I.testBit v).map
          fun I => (erdos1011S8EqPCode I, (1 : Int))),
          none, some (sz J)⟩
      else none
  singcapRows

def erdos1011S8EqGroupPriceW (ell alpha allow R J W smax : Nat) : List Erdos1011Row :=
  let U := erdos1011CapUniverse 8 ell alpha
  let sz : Nat → Int := fun I => (erdos1011Weight16 I : Int)
  let best : Nat := ((List.range 11).flatMap fun a =>
    (List.range 21).map fun b => erdos1011Row U R J a b).foldr
      min 1000000
  let priceWRows : List Erdos1011Row :=
    (List.range 11).flatMap fun a =>
      (List.range 21).filterMap fun b =>
        if erdos1011Row U R J a b ≤ best + 6 then
          some ⟨(U.map fun I =>
              (erdos1011S8EqPCode I, 2 * sz I)) ++
            (U.filterMap fun I =>
              if erdos1011Residue R J a b I = 0 then none
              else some (100 + I,
                (erdos1011Residue R J a b I : Int))),
            none, some (erdos1011Row U R J a b : Int)⟩
        else none
  priceWRows

theorem erdos1011_s8eq_eqRows_groups (ell alpha allow R J W smax : Nat) :
    erdos1011S8EqEqRows ell alpha allow R J W smax =
      erdos1011S8EqGroupAk ell alpha allow R J W smax ++
      erdos1011S8EqGroupDc ell alpha allow R J W smax ++
      erdos1011S8EqGroupCov ell alpha allow R J W smax ++
      erdos1011S8EqGroupRain ell alpha allow R J W smax ++
      erdos1011S8EqGroupPsub ell alpha allow R J W smax ++
      erdos1011S8EqGroupPdom ell alpha allow R J W smax ++
      erdos1011S8EqGroupPmin ell alpha allow R J W smax ++
      erdos1011S8EqGroupBcov ell alpha allow R J W smax ++
      erdos1011S8EqGroupExc ell alpha allow R J W smax ++
      erdos1011S8EqGroupQcov ell alpha allow R J W smax ++
      erdos1011S8EqGroupQcrit ell alpha allow R J W smax ++
      erdos1011S8EqGroupTail ell alpha allow R J W smax ++
      erdos1011S8EqGroupSingcap ell alpha allow R J W smax ++
      erdos1011S8EqGroupPriceW ell alpha allow R J W smax := by
  rfl
