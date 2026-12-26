import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange768Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange768Table : List Erdos1011PriceWitness := [
  ⟨768, 256, 10, 10, 20⟩,
  ⟨768, 512, 10, 10, 20⟩,
  ⟨768, 768, 0, 12, 24⟩,
  ⟨769, 1, 10, 8, 28⟩,
  ⟨769, 256, 10, 10, 30⟩,
  ⟨769, 257, 10, 10, 40⟩,
  ⟨769, 512, 10, 10, 30⟩,
  ⟨769, 513, 10, 10, 40⟩,
  ⟨769, 768, 8, 12, 40⟩,
  ⟨769, 769, 0, 12, 36⟩,
  ⟨770, 2, 10, 8, 28⟩,
  ⟨770, 256, 10, 10, 30⟩,
  ⟨770, 258, 10, 10, 40⟩,
  ⟨770, 512, 10, 10, 30⟩,
  ⟨770, 514, 10, 10, 40⟩,
  ⟨770, 768, 8, 12, 40⟩,
  ⟨770, 770, 0, 12, 36⟩,
  ⟨771, 1, 8, 8, 36⟩,
  ⟨771, 2, 8, 8, 36⟩,
  ⟨771, 256, 8, 8, 36⟩,
  ⟨771, 257, 8, 10, 54⟩,
  ⟨771, 258, 8, 10, 54⟩,
  ⟨771, 512, 8, 8, 36⟩,
  ⟨771, 513, 8, 10, 54⟩,
  ⟨771, 514, 8, 10, 54⟩,
  ⟨771, 768, 8, 10, 54⟩,
  ⟨771, 769, 6, 12, 60⟩,
  ⟨771, 770, 6, 12, 60⟩,
  ⟨772, 4, 10, 8, 28⟩,
  ⟨772, 256, 10, 10, 30⟩,
  ⟨772, 260, 10, 10, 40⟩,
  ⟨772, 512, 10, 10, 30⟩,
  ⟨772, 516, 10, 10, 40⟩,
  ⟨772, 768, 8, 12, 40⟩,
  ⟨772, 772, 0, 12, 36⟩,
  ⟨773, 1, 10, 6, 38⟩,
  ⟨773, 4, 10, 6, 38⟩,
  ⟨773, 5, 10, 8, 56⟩,
  ⟨773, 256, 8, 10, 40⟩,
  ⟨773, 257, 8, 10, 58⟩,
  ⟨773, 260, 8, 10, 58⟩,
  ⟨773, 261, 8, 10, 60⟩,
  ⟨773, 512, 8, 10, 40⟩,
  ⟨773, 513, 8, 10, 58⟩,
  ⟨773, 516, 8, 10, 58⟩,
  ⟨773, 517, 8, 10, 60⟩,
  ⟨773, 768, 6, 12, 52⟩,
  ⟨773, 769, 6, 12, 56⟩,
  ⟨773, 772, 6, 12, 56⟩,
  ⟨773, 773, 0, 12, 48⟩,
  ⟨774, 2, 8, 8, 36⟩,
  ⟨774, 4, 8, 8, 36⟩,
  ⟨774, 256, 8, 8, 36⟩,
  ⟨774, 258, 8, 10, 54⟩,
  ⟨774, 260, 8, 10, 54⟩,
  ⟨774, 512, 8, 8, 36⟩,
  ⟨774, 514, 8, 10, 54⟩,
  ⟨774, 516, 8, 10, 54⟩,
  ⟨774, 768, 8, 10, 54⟩,
  ⟨774, 770, 6, 12, 60⟩,
  ⟨774, 772, 6, 12, 60⟩,
  ⟨775, 1, 8, 6, 40⟩,
  ⟨775, 2, 8, 8, 40⟩,
  ⟨775, 4, 8, 6, 40⟩,
  ⟨775, 5, 8, 8, 64⟩,
  ⟨775, 256, 8, 8, 40⟩,
  ⟨775, 257, 8, 8, 66⟩,
  ⟨775, 258, 6, 10, 66⟩,
  ⟨775, 260, 8, 8, 66⟩,
  ⟨775, 261, 6, 10, 78⟩,
  ⟨775, 512, 8, 8, 40⟩,
  ⟨775, 513, 8, 8, 66⟩,
  ⟨775, 514, 6, 10, 66⟩,
  ⟨775, 516, 8, 8, 66⟩,
  ⟨775, 517, 6, 10, 78⟩,
  ⟨775, 768, 6, 10, 66⟩,
  ⟨775, 769, 6, 10, 76⟩,
  ⟨775, 770, 6, 10, 76⟩,
  ⟨775, 772, 6, 10, 76⟩,
  ⟨775, 773, 6, 10, 78⟩]

theorem erdos1011PriceS10A6L7EdgeRange768Keys : erdos1011PriceS10A6L7EdgeRange768Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange768Domain 768 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange768Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange768Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange768 {R J : Nat}
    (hR : 768 ≤ R ∧ R < 776) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange768Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange768Keys erdos1011PriceS10A6L7EdgeRange768Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange768
