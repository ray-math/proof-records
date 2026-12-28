import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange803Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange803Table : List Erdos1011PriceWitness := [
  ⟨803, 1, 8, 8, 46⟩,
  ⟨803, 2, 8, 8, 46⟩,
  ⟨803, 32, 8, 8, 46⟩,
  ⟨803, 33, 8, 10, 72⟩,
  ⟨803, 34, 8, 10, 72⟩,
  ⟨803, 256, 8, 8, 46⟩,
  ⟨803, 257, 8, 10, 72⟩,
  ⟨803, 258, 8, 10, 72⟩,
  ⟨803, 288, 8, 10, 72⟩,
  ⟨803, 289, 8, 10, 86⟩,
  ⟨803, 290, 8, 10, 86⟩,
  ⟨803, 512, 8, 8, 46⟩,
  ⟨803, 513, 8, 10, 72⟩,
  ⟨803, 514, 8, 10, 72⟩,
  ⟨803, 544, 8, 10, 72⟩,
  ⟨803, 545, 8, 10, 86⟩,
  ⟨803, 546, 8, 10, 86⟩,
  ⟨803, 768, 8, 10, 72⟩,
  ⟨803, 769, 8, 10, 86⟩,
  ⟨803, 770, 8, 10, 86⟩,
  ⟨803, 800, 6, 12, 82⟩,
  ⟨803, 801, 6, 12, 82⟩,
  ⟨803, 802, 6, 12, 82⟩,
  ⟨804, 4, 10, 8, 38⟩,
  ⟨804, 32, 10, 10, 40⟩,
  ⟨804, 36, 10, 10, 60⟩,
  ⟨804, 256, 10, 10, 40⟩,
  ⟨804, 260, 10, 10, 60⟩,
  ⟨804, 288, 8, 12, 62⟩,
  ⟨804, 292, 8, 12, 66⟩,
  ⟨804, 512, 10, 10, 40⟩,
  ⟨804, 516, 10, 10, 60⟩,
  ⟨804, 544, 8, 12, 62⟩,
  ⟨804, 548, 8, 12, 66⟩,
  ⟨804, 768, 8, 12, 62⟩,
  ⟨804, 772, 8, 12, 66⟩,
  ⟨804, 800, 6, 12, 64⟩,
  ⟨804, 804, 0, 14, 56⟩,
  ⟨805, 1, 10, 6, 48⟩,
  ⟨805, 4, 10, 6, 48⟩,
  ⟨805, 5, 8, 8, 76⟩,
  ⟨805, 32, 8, 10, 50⟩,
  ⟨805, 33, 8, 10, 76⟩,
  ⟨805, 36, 8, 10, 76⟩,
  ⟨805, 37, 8, 10, 86⟩,
  ⟨805, 256, 8, 10, 50⟩,
  ⟨805, 257, 8, 10, 76⟩,
  ⟨805, 260, 8, 10, 76⟩,
  ⟨805, 261, 8, 10, 86⟩,
  ⟨805, 288, 8, 10, 76⟩,
  ⟨805, 289, 8, 10, 88⟩,
  ⟨805, 292, 8, 10, 88⟩,
  ⟨805, 293, 8, 12, 84⟩,
  ⟨805, 512, 8, 10, 50⟩,
  ⟨805, 513, 8, 10, 76⟩,
  ⟨805, 516, 8, 10, 76⟩,
  ⟨805, 517, 8, 10, 86⟩,
  ⟨805, 544, 8, 10, 76⟩,
  ⟨805, 545, 8, 10, 88⟩,
  ⟨805, 548, 8, 10, 88⟩,
  ⟨805, 549, 8, 12, 84⟩,
  ⟨805, 768, 8, 10, 76⟩,
  ⟨805, 769, 8, 10, 88⟩,
  ⟨805, 772, 8, 10, 88⟩,
  ⟨805, 773, 8, 12, 84⟩,
  ⟨805, 800, 6, 12, 80⟩,
  ⟨805, 801, 4, 12, 80⟩,
  ⟨805, 804, 4, 12, 80⟩,
  ⟨805, 805, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange803Keys : erdos1011PriceS10A7L5EdgeRange803Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange803Domain 803 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange803Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange803Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange803 {R J : Nat}
    (hR : 803 ≤ R ∧ R < 806) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange803Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange803Keys erdos1011PriceS10A7L5EdgeRange803Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange803
