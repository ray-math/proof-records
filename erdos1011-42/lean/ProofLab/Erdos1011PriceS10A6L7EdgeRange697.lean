import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange697Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange697Table : List Erdos1011PriceWitness := [
  ⟨697, 1, 8, 4, 46⟩,
  ⟨697, 8, 8, 6, 48⟩,
  ⟨697, 9, 6, 6, 74⟩,
  ⟨697, 16, 6, 8, 48⟩,
  ⟨697, 17, 6, 8, 74⟩,
  ⟨697, 32, 8, 6, 46⟩,
  ⟨697, 33, 6, 6, 76⟩,
  ⟨697, 40, 6, 6, 76⟩,
  ⟨697, 41, 6, 8, 90⟩,
  ⟨697, 128, 6, 8, 48⟩,
  ⟨697, 129, 6, 8, 74⟩,
  ⟨697, 136, 6, 8, 74⟩,
  ⟨697, 137, 6, 8, 88⟩,
  ⟨697, 144, 6, 8, 74⟩,
  ⟨697, 145, 6, 8, 90⟩,
  ⟨697, 160, 6, 8, 74⟩,
  ⟨697, 161, 6, 8, 90⟩,
  ⟨697, 168, 6, 8, 90⟩,
  ⟨697, 169, 6, 8, 96⟩,
  ⟨697, 512, 6, 8, 48⟩,
  ⟨697, 513, 6, 8, 74⟩,
  ⟨697, 520, 6, 8, 74⟩,
  ⟨697, 521, 6, 8, 88⟩,
  ⟨697, 528, 6, 8, 74⟩,
  ⟨697, 529, 6, 8, 90⟩,
  ⟨697, 544, 6, 8, 74⟩,
  ⟨697, 545, 6, 8, 90⟩,
  ⟨697, 552, 6, 8, 90⟩,
  ⟨697, 553, 6, 8, 96⟩,
  ⟨697, 640, 6, 8, 74⟩,
  ⟨697, 641, 6, 8, 90⟩,
  ⟨697, 648, 6, 10, 90⟩,
  ⟨697, 649, 6, 10, 94⟩,
  ⟨697, 656, 4, 10, 86⟩,
  ⟨697, 657, 4, 10, 92⟩,
  ⟨697, 672, 6, 10, 90⟩,
  ⟨697, 673, 6, 10, 96⟩,
  ⟨697, 680, 4, 10, 96⟩,
  ⟨697, 681, 6, 10, 92⟩,
  ⟨698, 2, 8, 4, 46⟩,
  ⟨698, 8, 8, 6, 46⟩,
  ⟨698, 10, 6, 6, 76⟩,
  ⟨698, 16, 6, 8, 48⟩,
  ⟨698, 18, 6, 8, 74⟩,
  ⟨698, 32, 8, 6, 48⟩,
  ⟨698, 34, 6, 6, 74⟩,
  ⟨698, 40, 6, 6, 76⟩,
  ⟨698, 42, 6, 8, 90⟩,
  ⟨698, 128, 6, 8, 48⟩,
  ⟨698, 130, 6, 8, 74⟩,
  ⟨698, 136, 6, 8, 74⟩,
  ⟨698, 138, 6, 8, 90⟩,
  ⟨698, 144, 6, 8, 74⟩,
  ⟨698, 146, 6, 8, 90⟩,
  ⟨698, 160, 6, 8, 74⟩,
  ⟨698, 162, 6, 8, 88⟩,
  ⟨698, 168, 6, 8, 90⟩,
  ⟨698, 170, 6, 8, 96⟩,
  ⟨698, 512, 6, 8, 48⟩,
  ⟨698, 514, 6, 8, 74⟩,
  ⟨698, 520, 6, 8, 74⟩,
  ⟨698, 522, 6, 8, 90⟩,
  ⟨698, 528, 6, 8, 74⟩,
  ⟨698, 530, 6, 8, 90⟩,
  ⟨698, 544, 6, 8, 74⟩,
  ⟨698, 546, 6, 8, 88⟩,
  ⟨698, 552, 6, 8, 90⟩,
  ⟨698, 554, 6, 8, 96⟩,
  ⟨698, 640, 6, 8, 74⟩,
  ⟨698, 642, 6, 8, 90⟩,
  ⟨698, 648, 6, 10, 90⟩,
  ⟨698, 650, 6, 10, 96⟩,
  ⟨698, 656, 4, 10, 86⟩,
  ⟨698, 658, 4, 10, 92⟩,
  ⟨698, 672, 6, 10, 90⟩,
  ⟨698, 674, 6, 10, 94⟩,
  ⟨698, 680, 4, 10, 96⟩,
  ⟨698, 682, 6, 10, 92⟩]

theorem erdos1011PriceS10A6L7EdgeRange697Keys : erdos1011PriceS10A6L7EdgeRange697Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange697Domain 697 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange697Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange697Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange697 {R J : Nat}
    (hR : 697 ≤ R ∧ R < 699) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange697Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange697Keys erdos1011PriceS10A6L7EdgeRange697Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange697
