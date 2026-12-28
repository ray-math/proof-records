import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range632Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range632Table : List Erdos1011PriceWitness := [
  ⟨632, 8, 8, 8, 40⟩,
  ⟨632, 16, 8, 8, 40⟩,
  ⟨632, 32, 8, 8, 40⟩,
  ⟨632, 40, 8, 8, 64⟩,
  ⟨632, 48, 8, 8, 64⟩,
  ⟨632, 64, 8, 8, 40⟩,
  ⟨632, 72, 8, 8, 64⟩,
  ⟨632, 80, 8, 8, 64⟩,
  ⟨632, 96, 8, 8, 64⟩,
  ⟨632, 104, 8, 8, 72⟩,
  ⟨632, 112, 8, 8, 72⟩,
  ⟨632, 512, 8, 8, 40⟩,
  ⟨632, 520, 8, 8, 64⟩,
  ⟨632, 528, 8, 8, 64⟩,
  ⟨632, 544, 8, 8, 64⟩,
  ⟨632, 552, 8, 8, 72⟩,
  ⟨632, 560, 8, 8, 72⟩,
  ⟨632, 576, 8, 8, 64⟩,
  ⟨632, 584, 8, 8, 72⟩,
  ⟨632, 592, 8, 8, 72⟩,
  ⟨632, 608, 6, 8, 68⟩,
  ⟨632, 616, 6, 8, 60⟩,
  ⟨632, 624, 6, 8, 60⟩,
  ⟨633, 1, 8, 6, 48⟩,
  ⟨633, 8, 8, 6, 48⟩,
  ⟨633, 9, 6, 8, 80⟩,
  ⟨633, 16, 8, 8, 48⟩,
  ⟨633, 32, 8, 8, 48⟩,
  ⟨633, 33, 6, 8, 78⟩,
  ⟨633, 40, 6, 8, 78⟩,
  ⟨633, 41, 6, 8, 90⟩,
  ⟨633, 48, 6, 8, 76⟩,
  ⟨633, 64, 8, 8, 48⟩,
  ⟨633, 65, 6, 8, 78⟩,
  ⟨633, 72, 6, 8, 78⟩,
  ⟨633, 73, 6, 8, 90⟩,
  ⟨633, 80, 6, 8, 76⟩,
  ⟨633, 96, 6, 8, 76⟩,
  ⟨633, 97, 6, 8, 88⟩,
  ⟨633, 104, 6, 8, 88⟩,
  ⟨633, 105, 6, 8, 88⟩,
  ⟨633, 112, 6, 8, 86⟩,
  ⟨633, 512, 8, 8, 48⟩,
  ⟨633, 513, 6, 8, 78⟩,
  ⟨633, 520, 6, 8, 78⟩,
  ⟨633, 521, 6, 8, 90⟩,
  ⟨633, 528, 6, 8, 76⟩,
  ⟨633, 544, 6, 8, 76⟩,
  ⟨633, 545, 6, 8, 88⟩,
  ⟨633, 552, 6, 8, 88⟩,
  ⟨633, 553, 6, 8, 88⟩,
  ⟨633, 560, 6, 8, 86⟩,
  ⟨633, 576, 6, 8, 76⟩,
  ⟨633, 577, 6, 8, 88⟩,
  ⟨633, 584, 6, 8, 88⟩,
  ⟨633, 585, 6, 8, 88⟩,
  ⟨633, 592, 6, 8, 86⟩,
  ⟨633, 608, 6, 8, 86⟩,
  ⟨633, 609, 6, 8, 86⟩,
  ⟨633, 616, 6, 8, 86⟩,
  ⟨633, 624, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range632Keys : erdos1011PriceS10A4L5Range632Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range632Domain 632 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range632Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range632Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range632 {R J : Nat}
    (hR : 632 ≤ R ∧ R < 634) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range632Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range632Keys erdos1011PriceS10A4L5Range632Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range632
