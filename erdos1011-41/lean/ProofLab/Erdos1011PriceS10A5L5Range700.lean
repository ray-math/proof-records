import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range700Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range700Table : List Erdos1011PriceWitness := [
  ⟨700, 4, 8, 6, 48⟩,
  ⟨700, 8, 8, 8, 48⟩,
  ⟨700, 16, 8, 6, 48⟩,
  ⟨700, 20, 6, 8, 80⟩,
  ⟨700, 32, 8, 8, 48⟩,
  ⟨700, 36, 6, 8, 80⟩,
  ⟨700, 40, 6, 8, 80⟩,
  ⟨700, 48, 6, 8, 80⟩,
  ⟨700, 52, 6, 8, 96⟩,
  ⟨700, 128, 8, 8, 48⟩,
  ⟨700, 132, 6, 8, 80⟩,
  ⟨700, 136, 6, 8, 80⟩,
  ⟨700, 144, 6, 8, 80⟩,
  ⟨700, 148, 6, 8, 96⟩,
  ⟨700, 160, 6, 8, 80⟩,
  ⟨700, 164, 6, 10, 94⟩,
  ⟨700, 168, 6, 10, 92⟩,
  ⟨700, 176, 6, 10, 94⟩,
  ⟨700, 180, 6, 10, 96⟩,
  ⟨700, 512, 8, 8, 48⟩,
  ⟨700, 516, 6, 8, 80⟩,
  ⟨700, 520, 6, 8, 80⟩,
  ⟨700, 528, 6, 8, 80⟩,
  ⟨700, 532, 6, 8, 96⟩,
  ⟨700, 544, 6, 8, 80⟩,
  ⟨700, 548, 6, 10, 94⟩,
  ⟨700, 552, 6, 10, 92⟩,
  ⟨700, 560, 6, 10, 94⟩,
  ⟨700, 564, 6, 10, 96⟩,
  ⟨700, 640, 6, 8, 80⟩,
  ⟨700, 644, 6, 10, 94⟩,
  ⟨700, 648, 6, 10, 92⟩,
  ⟨700, 656, 6, 10, 94⟩,
  ⟨700, 660, 6, 10, 96⟩,
  ⟨700, 672, 6, 10, 92⟩,
  ⟨700, 676, 6, 10, 94⟩,
  ⟨700, 680, 4, 10, 92⟩,
  ⟨700, 688, 6, 10, 94⟩,
  ⟨700, 692, 6, 10, 84⟩]

theorem erdos1011PriceS10A5L5Range700Keys : erdos1011PriceS10A5L5Range700Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range700Domain 700 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range700Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range700Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range700 {R J : Nat}
    (hR : 700 ≤ R ∧ R < 701) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range700Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range700Keys erdos1011PriceS10A5L5Range700Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range700
