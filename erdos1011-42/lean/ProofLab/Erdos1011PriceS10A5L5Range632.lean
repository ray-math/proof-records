import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range632Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range632Table : List Erdos1011PriceWitness := [
  ⟨632, 8, 8, 8, 46⟩,
  ⟨632, 16, 8, 8, 46⟩,
  ⟨632, 32, 8, 8, 46⟩,
  ⟨632, 40, 8, 10, 72⟩,
  ⟨632, 48, 8, 10, 72⟩,
  ⟨632, 64, 8, 8, 46⟩,
  ⟨632, 72, 8, 10, 72⟩,
  ⟨632, 80, 8, 10, 72⟩,
  ⟨632, 96, 8, 10, 70⟩,
  ⟨632, 104, 8, 10, 80⟩,
  ⟨632, 112, 8, 10, 80⟩,
  ⟨632, 512, 8, 8, 46⟩,
  ⟨632, 520, 8, 10, 72⟩,
  ⟨632, 528, 8, 10, 72⟩,
  ⟨632, 544, 8, 10, 70⟩,
  ⟨632, 552, 8, 10, 80⟩,
  ⟨632, 560, 8, 10, 80⟩,
  ⟨632, 576, 8, 10, 70⟩,
  ⟨632, 584, 8, 10, 80⟩,
  ⟨632, 592, 8, 10, 80⟩,
  ⟨632, 608, 6, 10, 74⟩,
  ⟨632, 616, 6, 10, 68⟩,
  ⟨632, 624, 6, 10, 68⟩,
  ⟨633, 1, 8, 6, 48⟩,
  ⟨633, 8, 8, 6, 48⟩,
  ⟨633, 9, 6, 8, 80⟩,
  ⟨633, 16, 8, 8, 48⟩,
  ⟨633, 32, 8, 8, 48⟩,
  ⟨633, 33, 6, 8, 80⟩,
  ⟨633, 40, 6, 8, 80⟩,
  ⟨633, 41, 6, 8, 96⟩,
  ⟨633, 48, 6, 8, 80⟩,
  ⟨633, 64, 8, 8, 48⟩,
  ⟨633, 65, 6, 8, 80⟩,
  ⟨633, 72, 6, 8, 80⟩,
  ⟨633, 73, 6, 8, 96⟩,
  ⟨633, 80, 6, 8, 80⟩,
  ⟨633, 96, 6, 8, 80⟩,
  ⟨633, 97, 6, 10, 94⟩,
  ⟨633, 104, 6, 10, 94⟩,
  ⟨633, 105, 6, 10, 96⟩,
  ⟨633, 112, 6, 10, 92⟩,
  ⟨633, 512, 8, 8, 48⟩,
  ⟨633, 513, 6, 8, 80⟩,
  ⟨633, 520, 6, 8, 80⟩,
  ⟨633, 521, 6, 8, 96⟩,
  ⟨633, 528, 6, 8, 80⟩,
  ⟨633, 544, 6, 8, 80⟩,
  ⟨633, 545, 6, 10, 94⟩,
  ⟨633, 552, 6, 10, 94⟩,
  ⟨633, 553, 6, 10, 96⟩,
  ⟨633, 560, 6, 10, 92⟩,
  ⟨633, 576, 6, 8, 80⟩,
  ⟨633, 577, 6, 10, 94⟩,
  ⟨633, 584, 6, 10, 94⟩,
  ⟨633, 585, 6, 10, 96⟩,
  ⟨633, 592, 6, 10, 92⟩,
  ⟨633, 608, 6, 10, 92⟩,
  ⟨633, 609, 6, 10, 94⟩,
  ⟨633, 616, 6, 10, 94⟩,
  ⟨633, 617, 6, 10, 84⟩,
  ⟨633, 624, 4, 10, 92⟩]

theorem erdos1011PriceS10A5L5Range632Keys : erdos1011PriceS10A5L5Range632Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range632Domain 632 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range632Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range632Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range632 {R J : Nat}
    (hR : 632 ≤ R ∧ R < 634) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range632Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range632Keys erdos1011PriceS10A5L5Range632Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range632
