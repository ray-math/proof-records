import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange542Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange542Table : List Erdos1011PriceWitness := [
  ⟨542, 2, 10, 8, 56⟩,
  ⟨542, 4, 10, 10, 56⟩,
  ⟨542, 8, 10, 10, 56⟩,
  ⟨542, 10, 10, 10, 88⟩,
  ⟨542, 16, 10, 8, 56⟩,
  ⟨542, 18, 10, 10, 88⟩,
  ⟨542, 20, 10, 10, 88⟩,
  ⟨542, 512, 10, 10, 56⟩,
  ⟨542, 514, 10, 10, 88⟩,
  ⟨542, 516, 10, 12, 88⟩,
  ⟨542, 520, 10, 12, 88⟩,
  ⟨542, 522, 10, 12, 102⟩,
  ⟨542, 528, 10, 10, 88⟩,
  ⟨542, 530, 10, 12, 102⟩,
  ⟨542, 532, 10, 12, 102⟩,
  ⟨543, 1, 8, 8, 60⟩,
  ⟨543, 2, 8, 8, 60⟩,
  ⟨543, 4, 8, 8, 60⟩,
  ⟨543, 5, 8, 10, 94⟩,
  ⟨543, 8, 8, 8, 60⟩,
  ⟨543, 9, 8, 10, 94⟩,
  ⟨543, 10, 8, 10, 94⟩,
  ⟨543, 16, 8, 8, 60⟩,
  ⟨543, 18, 8, 10, 94⟩,
  ⟨543, 20, 8, 10, 94⟩,
  ⟨543, 512, 8, 8, 60⟩,
  ⟨543, 513, 8, 10, 94⟩,
  ⟨543, 514, 8, 10, 94⟩,
  ⟨543, 516, 8, 10, 94⟩,
  ⟨543, 517, 8, 12, 116⟩,
  ⟨543, 520, 8, 10, 94⟩,
  ⟨543, 521, 8, 12, 116⟩,
  ⟨543, 522, 8, 12, 116⟩,
  ⟨543, 528, 8, 10, 94⟩,
  ⟨543, 530, 8, 12, 116⟩,
  ⟨543, 532, 8, 12, 116⟩,
  ⟨544, 32, 10, 12, 32⟩,
  ⟨544, 512, 10, 12, 32⟩,
  ⟨544, 544, 0, 14, 28⟩,
  ⟨545, 1, 10, 10, 42⟩,
  ⟨545, 32, 10, 12, 38⟩,
  ⟨545, 33, 10, 12, 50⟩,
  ⟨545, 512, 10, 12, 38⟩,
  ⟨545, 513, 10, 12, 50⟩,
  ⟨545, 544, 8, 14, 48⟩,
  ⟨545, 545, 0, 14, 42⟩,
  ⟨546, 2, 10, 10, 42⟩,
  ⟨546, 32, 10, 12, 38⟩,
  ⟨546, 34, 10, 12, 50⟩,
  ⟨546, 512, 10, 12, 38⟩,
  ⟨546, 514, 10, 12, 50⟩,
  ⟨546, 544, 8, 14, 48⟩,
  ⟨546, 546, 0, 14, 42⟩,
  ⟨547, 1, 10, 10, 44⟩,
  ⟨547, 2, 10, 10, 44⟩,
  ⟨547, 32, 10, 10, 44⟩,
  ⟨547, 33, 10, 12, 66⟩,
  ⟨547, 34, 10, 12, 66⟩,
  ⟨547, 512, 10, 10, 44⟩,
  ⟨547, 513, 10, 12, 66⟩,
  ⟨547, 514, 10, 12, 66⟩,
  ⟨547, 544, 8, 12, 66⟩,
  ⟨547, 545, 8, 12, 70⟩,
  ⟨547, 546, 8, 12, 70⟩,
  ⟨548, 4, 10, 10, 42⟩,
  ⟨548, 32, 10, 12, 38⟩,
  ⟨548, 36, 10, 12, 50⟩,
  ⟨548, 512, 10, 12, 38⟩,
  ⟨548, 516, 10, 12, 50⟩,
  ⟨548, 544, 8, 14, 48⟩,
  ⟨548, 548, 0, 14, 42⟩]

theorem erdos1011PriceS10A7L5EdgeRange542Keys : erdos1011PriceS10A7L5EdgeRange542Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange542Domain 542 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange542Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange542Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange542 {R J : Nat}
    (hR : 542 ≤ R ∧ R < 549) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange542Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange542Keys erdos1011PriceS10A7L5EdgeRange542Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange542
