import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange540Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange540Table : List Erdos1011PriceWitness := [
  ⟨540, 4, 10, 8, 40⟩,
  ⟨540, 8, 10, 10, 40⟩,
  ⟨540, 16, 10, 8, 40⟩,
  ⟨540, 20, 10, 10, 60⟩,
  ⟨540, 512, 10, 10, 40⟩,
  ⟨540, 516, 8, 10, 62⟩,
  ⟨540, 520, 8, 12, 60⟩,
  ⟨540, 528, 8, 10, 62⟩,
  ⟨540, 532, 8, 12, 66⟩,
  ⟨541, 1, 10, 6, 48⟩,
  ⟨541, 4, 10, 8, 48⟩,
  ⟨541, 5, 8, 8, 76⟩,
  ⟨541, 8, 8, 10, 48⟩,
  ⟨541, 9, 8, 10, 74⟩,
  ⟨541, 16, 8, 8, 50⟩,
  ⟨541, 17, 8, 8, 74⟩,
  ⟨541, 20, 8, 8, 76⟩,
  ⟨541, 21, 8, 10, 86⟩,
  ⟨541, 512, 8, 10, 48⟩,
  ⟨541, 513, 8, 10, 74⟩,
  ⟨541, 516, 8, 10, 74⟩,
  ⟨541, 517, 8, 10, 86⟩,
  ⟨541, 520, 8, 10, 74⟩,
  ⟨541, 521, 8, 10, 86⟩,
  ⟨541, 528, 8, 10, 74⟩,
  ⟨541, 529, 8, 10, 84⟩,
  ⟨541, 532, 8, 10, 86⟩,
  ⟨541, 533, 8, 10, 84⟩,
  ⟨542, 2, 8, 8, 46⟩,
  ⟨542, 4, 8, 8, 46⟩,
  ⟨542, 8, 8, 8, 46⟩,
  ⟨542, 10, 8, 10, 72⟩,
  ⟨542, 16, 8, 8, 46⟩,
  ⟨542, 18, 8, 8, 72⟩,
  ⟨542, 20, 8, 10, 72⟩,
  ⟨542, 512, 8, 8, 46⟩,
  ⟨542, 514, 8, 10, 72⟩,
  ⟨542, 516, 8, 10, 72⟩,
  ⟨542, 520, 8, 10, 72⟩,
  ⟨542, 522, 8, 10, 86⟩,
  ⟨542, 528, 8, 10, 72⟩,
  ⟨542, 530, 8, 10, 84⟩,
  ⟨542, 532, 8, 10, 86⟩,
  ⟨543, 1, 8, 6, 48⟩,
  ⟨543, 2, 8, 8, 48⟩,
  ⟨543, 4, 8, 8, 48⟩,
  ⟨543, 5, 6, 8, 80⟩,
  ⟨543, 8, 8, 8, 48⟩,
  ⟨543, 9, 6, 8, 80⟩,
  ⟨543, 10, 6, 8, 80⟩,
  ⟨543, 16, 8, 6, 48⟩,
  ⟨543, 17, 6, 8, 80⟩,
  ⟨543, 18, 6, 8, 80⟩,
  ⟨543, 20, 6, 8, 80⟩,
  ⟨543, 21, 6, 8, 96⟩,
  ⟨543, 512, 8, 8, 48⟩,
  ⟨543, 513, 6, 8, 80⟩,
  ⟨543, 514, 6, 8, 80⟩,
  ⟨543, 516, 6, 8, 80⟩,
  ⟨543, 517, 6, 10, 96⟩,
  ⟨543, 520, 6, 8, 80⟩,
  ⟨543, 521, 6, 10, 96⟩,
  ⟨543, 522, 6, 10, 96⟩,
  ⟨543, 528, 6, 8, 80⟩,
  ⟨543, 529, 6, 8, 96⟩,
  ⟨543, 530, 6, 10, 96⟩,
  ⟨543, 532, 6, 10, 96⟩,
  ⟨543, 533, 6, 10, 102⟩,
  ⟨544, 32, 10, 10, 28⟩,
  ⟨544, 512, 10, 12, 22⟩,
  ⟨544, 544, 0, 12, 24⟩,
  ⟨545, 1, 10, 8, 36⟩,
  ⟨545, 32, 10, 8, 36⟩,
  ⟨545, 33, 10, 10, 46⟩,
  ⟨545, 512, 8, 12, 32⟩,
  ⟨545, 513, 8, 12, 42⟩,
  ⟨545, 544, 8, 12, 42⟩,
  ⟨545, 545, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L7EdgeRange540Keys : erdos1011PriceS10A6L7EdgeRange540Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange540Domain 540 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange540Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange540Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange540 {R J : Nat}
    (hR : 540 ≤ R ∧ R < 546) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange540Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange540Keys erdos1011PriceS10A6L7EdgeRange540Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange540
