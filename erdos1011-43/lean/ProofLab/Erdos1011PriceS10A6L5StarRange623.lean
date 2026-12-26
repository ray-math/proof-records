import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange623Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange623Table : List Erdos1011PriceWitness := [
  ⟨623, 1, 6, 4, 52⟩,
  ⟨623, 2, 6, 6, 52⟩,
  ⟨623, 4, 6, 6, 52⟩,
  ⟨623, 5, 6, 6, 84⟩,
  ⟨623, 8, 6, 4, 52⟩,
  ⟨623, 9, 6, 6, 84⟩,
  ⟨623, 10, 6, 6, 84⟩,
  ⟨623, 32, 6, 6, 52⟩,
  ⟨623, 33, 6, 6, 84⟩,
  ⟨623, 34, 6, 8, 84⟩,
  ⟨623, 36, 6, 8, 84⟩,
  ⟨623, 37, 6, 8, 106⟩,
  ⟨623, 40, 6, 6, 84⟩,
  ⟨623, 41, 6, 8, 106⟩,
  ⟨623, 42, 6, 8, 106⟩,
  ⟨623, 64, 6, 6, 52⟩,
  ⟨623, 65, 6, 6, 84⟩,
  ⟨623, 66, 6, 8, 84⟩,
  ⟨623, 68, 6, 8, 84⟩,
  ⟨623, 69, 6, 8, 106⟩,
  ⟨623, 72, 6, 6, 84⟩,
  ⟨623, 73, 6, 8, 106⟩,
  ⟨623, 74, 6, 8, 106⟩,
  ⟨623, 96, 6, 8, 84⟩,
  ⟨623, 97, 6, 8, 106⟩,
  ⟨623, 98, 4, 10, 106⟩,
  ⟨623, 100, 4, 10, 106⟩,
  ⟨623, 101, 4, 10, 116⟩,
  ⟨623, 104, 6, 8, 106⟩,
  ⟨623, 105, 5, 10, 120⟩,
  ⟨623, 106, 4, 10, 116⟩,
  ⟨623, 512, 6, 6, 52⟩,
  ⟨623, 513, 6, 6, 84⟩,
  ⟨623, 514, 6, 8, 84⟩,
  ⟨623, 516, 6, 8, 84⟩,
  ⟨623, 517, 6, 8, 106⟩,
  ⟨623, 520, 6, 6, 84⟩,
  ⟨623, 521, 6, 8, 106⟩,
  ⟨623, 522, 6, 8, 106⟩,
  ⟨623, 544, 6, 8, 84⟩,
  ⟨623, 545, 6, 8, 106⟩,
  ⟨623, 546, 4, 10, 106⟩,
  ⟨623, 548, 4, 10, 106⟩,
  ⟨623, 549, 4, 10, 116⟩,
  ⟨623, 552, 6, 8, 106⟩,
  ⟨623, 553, 5, 10, 120⟩,
  ⟨623, 554, 4, 10, 116⟩,
  ⟨623, 576, 6, 8, 84⟩,
  ⟨623, 577, 6, 8, 106⟩,
  ⟨623, 578, 4, 10, 106⟩,
  ⟨623, 580, 4, 10, 106⟩,
  ⟨623, 581, 4, 10, 116⟩,
  ⟨623, 584, 6, 8, 106⟩,
  ⟨623, 585, 5, 10, 120⟩,
  ⟨623, 586, 4, 10, 116⟩,
  ⟨623, 608, 4, 10, 104⟩,
  ⟨623, 609, 4, 10, 114⟩,
  ⟨623, 610, 4, 12, 110⟩,
  ⟨623, 612, 4, 12, 110⟩,
  ⟨623, 613, 4, 12, 112⟩,
  ⟨623, 616, 4, 10, 114⟩,
  ⟨623, 617, 4, 12, 120⟩,
  ⟨623, 618, 4, 12, 112⟩,
  ⟨624, 16, 10, 8, 38⟩,
  ⟨624, 32, 10, 10, 40⟩,
  ⟨624, 48, 10, 10, 60⟩,
  ⟨624, 64, 10, 10, 40⟩,
  ⟨624, 80, 10, 10, 60⟩,
  ⟨624, 96, 8, 12, 62⟩,
  ⟨624, 112, 8, 12, 66⟩,
  ⟨624, 512, 10, 10, 40⟩,
  ⟨624, 528, 10, 10, 60⟩,
  ⟨624, 544, 8, 12, 62⟩,
  ⟨624, 560, 8, 12, 66⟩,
  ⟨624, 576, 8, 12, 62⟩,
  ⟨624, 592, 8, 12, 66⟩,
  ⟨624, 608, 6, 12, 58⟩,
  ⟨624, 624, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L5StarRange623Keys : erdos1011PriceS10A6L5StarRange623Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange623Domain 623 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange623Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange623Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange623 {R J : Nat}
    (hR : 623 ≤ R ∧ R < 625) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange623Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange623Keys erdos1011PriceS10A6L5StarRange623Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange623
