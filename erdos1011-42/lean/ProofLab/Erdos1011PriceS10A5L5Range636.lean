import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range636Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range636Table : List Erdos1011PriceWitness := [
  ⟨636, 4, 8, 6, 48⟩,
  ⟨636, 8, 8, 8, 48⟩,
  ⟨636, 16, 8, 6, 48⟩,
  ⟨636, 20, 6, 8, 80⟩,
  ⟨636, 32, 8, 8, 48⟩,
  ⟨636, 36, 6, 8, 80⟩,
  ⟨636, 40, 6, 8, 80⟩,
  ⟨636, 48, 6, 8, 80⟩,
  ⟨636, 52, 6, 8, 96⟩,
  ⟨636, 64, 8, 8, 48⟩,
  ⟨636, 68, 6, 8, 80⟩,
  ⟨636, 72, 6, 8, 80⟩,
  ⟨636, 80, 6, 8, 80⟩,
  ⟨636, 84, 6, 8, 96⟩,
  ⟨636, 96, 6, 8, 80⟩,
  ⟨636, 100, 6, 10, 94⟩,
  ⟨636, 104, 6, 10, 92⟩,
  ⟨636, 112, 6, 10, 94⟩,
  ⟨636, 116, 6, 10, 96⟩,
  ⟨636, 512, 8, 8, 48⟩,
  ⟨636, 516, 6, 8, 80⟩,
  ⟨636, 520, 6, 8, 80⟩,
  ⟨636, 528, 6, 8, 80⟩,
  ⟨636, 532, 6, 8, 96⟩,
  ⟨636, 544, 6, 8, 80⟩,
  ⟨636, 548, 6, 10, 94⟩,
  ⟨636, 552, 6, 10, 92⟩,
  ⟨636, 560, 6, 10, 94⟩,
  ⟨636, 564, 6, 10, 96⟩,
  ⟨636, 576, 6, 8, 80⟩,
  ⟨636, 580, 6, 10, 94⟩,
  ⟨636, 584, 6, 10, 92⟩,
  ⟨636, 592, 6, 10, 94⟩,
  ⟨636, 596, 6, 10, 96⟩,
  ⟨636, 608, 6, 10, 92⟩,
  ⟨636, 612, 6, 10, 94⟩,
  ⟨636, 616, 4, 10, 92⟩,
  ⟨636, 624, 6, 10, 94⟩,
  ⟨636, 628, 6, 10, 84⟩]

theorem erdos1011PriceS10A5L5Range636Keys : erdos1011PriceS10A5L5Range636Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range636Domain 636 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range636Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range636Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range636 {R J : Nat}
    (hR : 636 ≤ R ∧ R < 637) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range636Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range636Keys erdos1011PriceS10A5L5Range636Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range636
