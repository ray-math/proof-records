import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange768Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange768Table : List Erdos1011PriceWitness := [
  ⟨768, 256, 10, 12, 32⟩,
  ⟨768, 512, 10, 12, 32⟩,
  ⟨768, 768, 0, 14, 28⟩,
  ⟨769, 1, 10, 10, 42⟩,
  ⟨769, 256, 10, 12, 38⟩,
  ⟨769, 257, 10, 12, 50⟩,
  ⟨769, 512, 10, 12, 38⟩,
  ⟨769, 513, 10, 12, 50⟩,
  ⟨769, 768, 8, 14, 48⟩,
  ⟨769, 769, 0, 14, 42⟩,
  ⟨770, 2, 10, 10, 42⟩,
  ⟨770, 256, 10, 12, 38⟩,
  ⟨770, 258, 10, 12, 50⟩,
  ⟨770, 512, 10, 12, 38⟩,
  ⟨770, 514, 10, 12, 50⟩,
  ⟨770, 768, 8, 14, 48⟩,
  ⟨770, 770, 0, 14, 42⟩,
  ⟨771, 1, 10, 10, 44⟩,
  ⟨771, 2, 10, 10, 44⟩,
  ⟨771, 256, 10, 10, 44⟩,
  ⟨771, 257, 10, 12, 66⟩,
  ⟨771, 258, 10, 12, 66⟩,
  ⟨771, 512, 10, 10, 44⟩,
  ⟨771, 513, 10, 12, 66⟩,
  ⟨771, 514, 10, 12, 66⟩,
  ⟨771, 768, 8, 12, 66⟩,
  ⟨771, 769, 8, 12, 70⟩,
  ⟨771, 770, 8, 12, 70⟩,
  ⟨772, 4, 10, 10, 42⟩,
  ⟨772, 256, 10, 12, 38⟩,
  ⟨772, 260, 10, 12, 50⟩,
  ⟨772, 512, 10, 12, 38⟩,
  ⟨772, 516, 10, 12, 50⟩,
  ⟨772, 768, 8, 14, 48⟩,
  ⟨772, 772, 0, 14, 42⟩,
  ⟨773, 1, 10, 8, 48⟩,
  ⟨773, 4, 10, 8, 48⟩,
  ⟨773, 5, 10, 10, 68⟩,
  ⟨773, 256, 10, 12, 46⟩,
  ⟨773, 257, 10, 12, 68⟩,
  ⟨773, 260, 10, 12, 68⟩,
  ⟨773, 261, 10, 12, 70⟩,
  ⟨773, 512, 10, 12, 46⟩,
  ⟨773, 513, 10, 12, 68⟩,
  ⟨773, 516, 10, 12, 68⟩,
  ⟨773, 517, 10, 12, 70⟩,
  ⟨773, 768, 8, 12, 64⟩,
  ⟨773, 769, 8, 12, 68⟩,
  ⟨773, 772, 8, 12, 68⟩,
  ⟨773, 773, 0, 14, 56⟩,
  ⟨774, 2, 10, 10, 44⟩,
  ⟨774, 4, 10, 10, 44⟩,
  ⟨774, 256, 10, 10, 44⟩,
  ⟨774, 258, 10, 12, 66⟩,
  ⟨774, 260, 10, 12, 66⟩,
  ⟨774, 512, 10, 10, 44⟩,
  ⟨774, 514, 10, 12, 66⟩,
  ⟨774, 516, 10, 12, 66⟩,
  ⟨774, 768, 8, 12, 66⟩,
  ⟨774, 770, 8, 12, 70⟩,
  ⟨774, 772, 8, 12, 70⟩,
  ⟨775, 1, 10, 8, 50⟩,
  ⟨775, 2, 10, 10, 50⟩,
  ⟨775, 4, 10, 8, 50⟩,
  ⟨775, 5, 8, 10, 80⟩,
  ⟨775, 256, 10, 10, 50⟩,
  ⟨775, 257, 8, 10, 80⟩,
  ⟨775, 258, 8, 10, 80⟩,
  ⟨775, 260, 8, 10, 80⟩,
  ⟨775, 261, 8, 10, 92⟩,
  ⟨775, 512, 10, 10, 50⟩,
  ⟨775, 513, 8, 10, 80⟩,
  ⟨775, 514, 8, 10, 80⟩,
  ⟨775, 516, 8, 10, 80⟩,
  ⟨775, 517, 8, 10, 92⟩,
  ⟨775, 768, 8, 10, 80⟩,
  ⟨775, 769, 8, 12, 92⟩,
  ⟨775, 770, 8, 12, 92⟩,
  ⟨775, 772, 8, 12, 92⟩,
  ⟨775, 773, 8, 12, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange768Keys : erdos1011PriceS10A7L5EdgeRange768Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange768Domain 768 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange768Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange768Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange768 {R J : Nat}
    (hR : 768 ≤ R ∧ R < 776) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange768Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange768Keys erdos1011PriceS10A7L5EdgeRange768Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange768
