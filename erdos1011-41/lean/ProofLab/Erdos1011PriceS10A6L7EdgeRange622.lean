import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange622Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange622Table : List Erdos1011PriceWitness := [
  ⟨622, 2, 8, 6, 52⟩,
  ⟨622, 4, 8, 8, 52⟩,
  ⟨622, 8, 8, 6, 52⟩,
  ⟨622, 10, 8, 8, 84⟩,
  ⟨622, 32, 8, 6, 52⟩,
  ⟨622, 34, 8, 8, 84⟩,
  ⟨622, 36, 6, 8, 86⟩,
  ⟨622, 40, 8, 8, 86⟩,
  ⟨622, 42, 8, 8, 104⟩,
  ⟨622, 64, 8, 6, 52⟩,
  ⟨622, 66, 8, 8, 86⟩,
  ⟨622, 68, 6, 8, 86⟩,
  ⟨622, 72, 8, 8, 84⟩,
  ⟨622, 74, 8, 8, 104⟩,
  ⟨622, 512, 8, 8, 52⟩,
  ⟨622, 514, 6, 8, 86⟩,
  ⟨622, 516, 6, 10, 78⟩,
  ⟨622, 520, 6, 8, 86⟩,
  ⟨622, 522, 6, 10, 100⟩,
  ⟨622, 544, 6, 8, 86⟩,
  ⟨622, 546, 6, 10, 100⟩,
  ⟨622, 548, 6, 10, 94⟩,
  ⟨622, 552, 6, 10, 102⟩,
  ⟨622, 554, 6, 10, 106⟩,
  ⟨622, 576, 6, 8, 86⟩,
  ⟨622, 578, 6, 10, 102⟩,
  ⟨622, 580, 6, 10, 94⟩,
  ⟨622, 584, 6, 10, 100⟩,
  ⟨622, 586, 6, 10, 106⟩,
  ⟨623, 1, 6, 6, 52⟩,
  ⟨623, 2, 6, 6, 52⟩,
  ⟨623, 4, 6, 6, 52⟩,
  ⟨623, 5, 6, 8, 84⟩,
  ⟨623, 8, 6, 4, 52⟩,
  ⟨623, 9, 6, 6, 84⟩,
  ⟨623, 10, 6, 6, 84⟩,
  ⟨623, 32, 6, 4, 52⟩,
  ⟨623, 33, 6, 6, 84⟩,
  ⟨623, 34, 6, 6, 84⟩,
  ⟨623, 36, 6, 6, 84⟩,
  ⟨623, 37, 6, 8, 106⟩,
  ⟨623, 40, 6, 6, 84⟩,
  ⟨623, 41, 6, 8, 106⟩,
  ⟨623, 42, 6, 8, 106⟩,
  ⟨623, 64, 6, 6, 52⟩,
  ⟨623, 66, 6, 8, 84⟩,
  ⟨623, 68, 6, 8, 84⟩,
  ⟨623, 72, 6, 6, 84⟩,
  ⟨623, 74, 6, 8, 106⟩,
  ⟨623, 512, 6, 6, 52⟩,
  ⟨623, 513, 6, 8, 84⟩,
  ⟨623, 514, 6, 8, 84⟩,
  ⟨623, 516, 6, 8, 84⟩,
  ⟨623, 517, 4, 10, 106⟩,
  ⟨623, 520, 6, 6, 84⟩,
  ⟨623, 521, 6, 8, 106⟩,
  ⟨623, 522, 6, 8, 106⟩,
  ⟨623, 544, 6, 6, 84⟩,
  ⟨623, 545, 6, 8, 106⟩,
  ⟨623, 546, 6, 8, 106⟩,
  ⟨623, 548, 6, 8, 106⟩,
  ⟨623, 549, 4, 10, 116⟩,
  ⟨623, 552, 6, 8, 106⟩,
  ⟨623, 553, 5, 10, 120⟩,
  ⟨623, 554, 5, 10, 120⟩,
  ⟨623, 576, 6, 8, 84⟩,
  ⟨623, 578, 4, 10, 106⟩,
  ⟨623, 580, 4, 10, 104⟩,
  ⟨623, 584, 6, 8, 106⟩,
  ⟨623, 586, 4, 10, 116⟩,
  ⟨624, 16, 10, 8, 40⟩,
  ⟨624, 32, 10, 10, 40⟩,
  ⟨624, 64, 10, 8, 40⟩,
  ⟨624, 80, 10, 10, 60⟩,
  ⟨624, 512, 10, 10, 40⟩,
  ⟨624, 528, 8, 10, 62⟩,
  ⟨624, 544, 8, 12, 60⟩,
  ⟨624, 576, 8, 10, 62⟩,
  ⟨624, 592, 8, 12, 66⟩]

theorem erdos1011PriceS10A6L7EdgeRange622Keys : erdos1011PriceS10A6L7EdgeRange622Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange622Domain 622 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange622Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange622Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange622 {R J : Nat}
    (hR : 622 ≤ R ∧ R < 625) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange622Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange622Keys erdos1011PriceS10A6L7EdgeRange622Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange622
