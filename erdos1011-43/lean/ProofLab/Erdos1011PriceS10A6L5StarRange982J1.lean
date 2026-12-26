import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange982J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (848 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange982J1Table : List Erdos1011PriceWitness := [
  ⟨982, 848, 4, 10, 104⟩,
  ⟨982, 850, 4, 10, 108⟩,
  ⟨982, 852, 4, 10, 108⟩,
  ⟨982, 896, 4, 10, 94⟩,
  ⟨982, 898, 4, 10, 104⟩,
  ⟨982, 900, 4, 10, 104⟩,
  ⟨982, 912, 4, 10, 104⟩,
  ⟨982, 914, 4, 10, 108⟩,
  ⟨982, 916, 4, 10, 108⟩,
  ⟨982, 960, 2, 12, 94⟩,
  ⟨982, 962, 0, 12, 92⟩,
  ⟨982, 964, 0, 12, 92⟩,
  ⟨982, 976, 0, 12, 92⟩,
  ⟨982, 978, 0, 12, 88⟩,
  ⟨982, 980, 0, 12, 88⟩]

theorem erdos1011PriceS10A6L5StarRange982J1Keys : erdos1011PriceS10A6L5StarRange982J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange982J1Domain 982 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange982J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange982J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange982J1 {R J : Nat}
    (hR : 982 ≤ R ∧ R < 983) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 848 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange982J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange982J1Keys erdos1011PriceS10A6L5StarRange982J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange982J1
