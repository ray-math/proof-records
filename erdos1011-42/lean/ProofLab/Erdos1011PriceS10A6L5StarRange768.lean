import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange768Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange768Table : List Erdos1011PriceWitness := [
  ⟨768, 256, 10, 12, 32⟩,
  ⟨768, 512, 10, 12, 32⟩,
  ⟨768, 768, 0, 12, 24⟩,
  ⟨769, 1, 10, 10, 42⟩,
  ⟨769, 256, 10, 12, 38⟩,
  ⟨769, 257, 10, 12, 50⟩,
  ⟨769, 512, 10, 12, 38⟩,
  ⟨769, 513, 10, 12, 50⟩,
  ⟨769, 768, 8, 12, 44⟩,
  ⟨769, 769, 0, 12, 36⟩,
  ⟨770, 2, 10, 10, 42⟩,
  ⟨770, 256, 10, 12, 38⟩,
  ⟨770, 258, 10, 12, 50⟩,
  ⟨770, 512, 10, 12, 38⟩,
  ⟨770, 514, 10, 12, 50⟩,
  ⟨770, 768, 8, 12, 44⟩,
  ⟨770, 770, 0, 12, 36⟩,
  ⟨771, 1, 10, 10, 44⟩,
  ⟨771, 2, 10, 10, 44⟩,
  ⟨771, 256, 10, 10, 44⟩,
  ⟨771, 257, 10, 12, 66⟩,
  ⟨771, 258, 10, 12, 66⟩,
  ⟨771, 512, 10, 10, 44⟩,
  ⟨771, 513, 10, 12, 66⟩,
  ⟨771, 514, 10, 12, 66⟩,
  ⟨771, 768, 8, 12, 64⟩,
  ⟨771, 769, 8, 12, 64⟩,
  ⟨771, 770, 8, 12, 64⟩,
  ⟨772, 4, 10, 10, 42⟩,
  ⟨772, 256, 10, 12, 38⟩,
  ⟨772, 260, 10, 12, 50⟩,
  ⟨772, 512, 10, 12, 38⟩,
  ⟨772, 516, 10, 12, 50⟩,
  ⟨772, 768, 8, 12, 44⟩,
  ⟨772, 772, 0, 12, 36⟩,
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
  ⟨773, 768, 8, 12, 60⟩,
  ⟨773, 769, 8, 12, 62⟩,
  ⟨773, 772, 8, 12, 62⟩,
  ⟨773, 773, 0, 12, 48⟩,
  ⟨774, 2, 10, 10, 44⟩,
  ⟨774, 4, 10, 10, 44⟩,
  ⟨774, 256, 10, 10, 44⟩,
  ⟨774, 258, 10, 12, 66⟩,
  ⟨774, 260, 10, 12, 66⟩,
  ⟨774, 512, 10, 10, 44⟩,
  ⟨774, 514, 10, 12, 66⟩,
  ⟨774, 516, 10, 12, 66⟩,
  ⟨774, 768, 8, 12, 64⟩,
  ⟨774, 770, 8, 12, 64⟩,
  ⟨774, 772, 8, 12, 64⟩,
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
  ⟨775, 769, 8, 12, 90⟩,
  ⟨775, 770, 8, 12, 88⟩,
  ⟨775, 772, 8, 12, 90⟩,
  ⟨775, 773, 8, 12, 84⟩]

theorem erdos1011PriceS10A6L5StarRange768Keys : erdos1011PriceS10A6L5StarRange768Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange768Domain 768 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange768Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange768Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange768 {R J : Nat}
    (hR : 768 ≤ R ∧ R < 776) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange768Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange768Keys erdos1011PriceS10A6L5StarRange768Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange768
