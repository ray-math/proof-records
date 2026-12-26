import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange982J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (848 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange982J1Table : List Erdos1011PriceWitness := [
  ⟨982, 848, 4, 10, 104⟩,
  ⟨982, 850, 4, 10, 108⟩,
  ⟨982, 852, 4, 10, 108⟩,
  ⟨982, 896, 4, 10, 94⟩,
  ⟨982, 898, 4, 10, 104⟩,
  ⟨982, 900, 4, 10, 104⟩,
  ⟨982, 912, 4, 10, 104⟩,
  ⟨982, 914, 4, 10, 108⟩,
  ⟨982, 916, 4, 10, 108⟩,
  ⟨982, 960, 2, 12, 96⟩,
  ⟨982, 962, 2, 12, 96⟩,
  ⟨982, 964, 2, 12, 96⟩,
  ⟨982, 976, 2, 12, 98⟩,
  ⟨982, 978, 0, 12, 98⟩,
  ⟨982, 980, 0, 12, 98⟩]

theorem erdos1011PriceS10A7L5EdgeRange982J1Keys : erdos1011PriceS10A7L5EdgeRange982J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange982J1Domain 982 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange982J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange982J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange982J1 {R J : Nat}
    (hR : 982 ≤ R ∧ R < 983) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 848 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange982J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange982J1Keys erdos1011PriceS10A7L5EdgeRange982J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange982J1
